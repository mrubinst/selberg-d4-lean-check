import SelbergFPRS.Params
import SelbergFPRS.Inputs
import SelbergFPRS.Bessel
import SelbergFPRS.Dop
import SelbergFPRS.Exceptional
import SelbergFPRS.Kernel.Weight
import SelbergFPRS.Kernel.Dyadic

/-!
# The Fourier correction: Lemmas 5.1 and 5.2

Module **Kernel**. Uses the interfaces of Bessel (`Jb_decay`, `Jb_contDiff`), Dop (`Dw_props`,
`taylor_D`, `Dw_measurable`, `ordinary_measurable`) and Exceptional (`exceptional`).

Layout of the proof:
* `Kernel/Regularity.lean`: measurability of `L` in `(x, y)`, continuity in `y`.
* `Kernel/Pointwise.lean`: (5.6)–(5.7), via `taylor_D` and `Jb_decay`.
* `Kernel/Lstar.lean`: (5.8)–(5.9), i.e. Lemma 5.1 (5.5).
* `Kernel/Weight.lean`: the exponents (5.12) and measurability of `x ↦ ‖L_x‖_*`.
* `Kernel/Dyadic.lean`: the dyadic sums (5.13)–(5.14) over the exceptional set.
* here: Lemma 5.2 (5.11) in the summed form of the interface.
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF

/-- Regularity of `L_x(y)`: joint measurability and continuity in `y > 0`. -/
theorem Lx_measurable (Y : ℕ) : Measurable (Function.uncurry (Lx Y)) :=
  KernelAux.Lx_measurable' Y

theorem Lx_continuousOn (Y : ℕ) (x : ℝ) : ContinuousOn (Lx Y x) (Set.Ioi 0) :=
  (KernelAux.Lx_continuous Y x).continuousOn

namespace KernelAux

lemma Lstar_nonneg (Y : ℕ) (x : ℝ) : 0 ≤ Lstar Y x :=
  add_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ hy =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (abs_nonneg _))
    (Real.iSup_nonneg fun y => mul_nonneg (Real.rpow_nonneg (le_of_lt y.2) _) (abs_nonneg _))

lemma Lstar_zero (Y : ℕ) : Lstar Y 0 = 0 := by
  simp [Lstar, Lx]

/-- The final bookkeeping of Lemma 5.2. -/
lemma final_ineq {K Y₁ Y₂ W S CE D D₁ D₂ : ℝ} (hK : 0 ≤ K) (hY₂ : 0 ≤ Y₂) (hYY : Y₂ ≤ Y₁)
    (hW : 0 ≤ W) (hS : 0 ≤ S) (hCE : 0 ≤ CE) (hD : 0 ≤ D) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hDD : D ≤ D₁ + D₂) :
    K * Y₁ * W + K * Y₂ * S * (CE * D) ≤ K * (1 + CE * D₁ + CE * D₂) * Y₁ * (W + S) := by
  have hY₁ : 0 ≤ Y₁ := hY₂.trans hYY
  have h1 : K * Y₂ * S * (CE * D) ≤ K * Y₁ * S * (CE * (D₁ + D₂)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYY hK) hS)
      (mul_le_mul_of_nonneg_left hDD hCE) (mul_nonneg hCE hD)
      (mul_nonneg (mul_nonneg hK hY₁) hS)
  have h2 : K * (1 + CE * D₁ + CE * D₂) * Y₁ * (W + S) = K * Y₁ * W +
      K * Y₁ * S * (CE * (D₁ + D₂)) + K * Y₁ * S + K * Y₁ * W * (CE * D₁ + CE * D₂) := by ring
  have h3 : 0 ≤ K * Y₁ * S := mul_nonneg (mul_nonneg hK hY₁) hS
  have h4 : 0 ≤ K * Y₁ * W * (CE * D₁ + CE * D₂) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK hY₁) hW)
      (add_nonneg (mul_nonneg hCE hD₁) (mul_nonneg hCE hD₂))
  rw [h2]; linarith

end KernelAux

/-- Lemma 5.1 (5.5), with Lemma 5.2 (5.11) in summed form: the two parts of `‖L_x‖_*` are
finite, and summed against an input, or integrated against a density, they are
`≤ C Y^{-0.996}` times its norm. -/
theorem kernel_bound (hS : SelbergMeanSquare) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop,
    (∀ x : ℝ, 0 < x →
      IntegrableOn (fun y => y ^ (-κ) * |Lx Y x y|) (Set.Ioi 0) ∧
      BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|)) ∧
    (∀ z : ℕ → ℝ, InBounded z →
      Summable (fun n : ℕ => |z n| * Lstar Y n) ∧
      ∑' n : ℕ, |z n| * Lstar Y n ≤ C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z) ∧
    (∀ f : ℝ → ℝ, DensOK f →
      IntegrableOn (fun x => |f x| * Lstar Y x) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), |f x| * Lstar Y x ≤ C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * dnorm f) := by
  classical
  obtain ⟨K, hK, hev⟩ := KernelAux.lstar_weight
  obtain ⟨CE, X₀, hCE, hE⟩ := exceptional hS
  obtain ⟨h1a, h1b⟩ := KernelAux.two_rpow_facts (show (341 / 500 : ℝ) < 18277 / 25000 by norm_num)
  obtain ⟨h2a, h2b⟩ := KernelAux.two_rpow_facts (show (341 / 500 : ℝ) < 18377 / 25000 by norm_num)
  set D₁ : ℝ := 1 / (1 - (2 : ℝ) ^ ((341 / 500 : ℝ) - 18277 / 25000)) with hD₁
  set D₂ : ℝ := 1 / (1 - (2 : ℝ) ^ ((341 / 500 : ℝ) - 18377 / 25000)) with hD₂
  have hD₁0 : 0 < D₁ := by rw [hD₁]; exact div_pos one_pos (by linarith)
  have hD₂0 : 0 < D₂ := by rw [hD₂]; exact div_pos one_pos (by linarith)
  refine ⟨K * (1 + CE * D₁ + CE * D₂), by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1, eventually_ge_atTop ⌈X₀⌉₊] with Y hW hY1 hYX
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hY1' : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hYX' : X₀ ≤ (Y : ℝ) := Nat.ceil_le.mp hYX
  have hXi : ∀ i : ℕ, X₀ ≤ (2 : ℝ) ^ i * Y := fun i => by
    have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    nlinarith
  set Y₁ : ℝ := (Y : ℝ) ^ (-(249 / 250 : ℝ)) with hY₁
  set Y₂ : ℝ := (Y : ℝ) ^ (-(249 / 125 : ℝ)) with hY₂
  have hY₁0 : 0 ≤ Y₁ := Real.rpow_nonneg hYpos.le _
  have hY₂0 : 0 ≤ Y₂ := Real.rpow_nonneg hYpos.le _
  have hYY : Y₂ ≤ Y₁ := Real.rpow_le_rpow_of_exponent_le hY1' (by norm_num)
  refine ⟨fun x hx => ⟨(hW x hx).1, (hW x hx).2.1⟩, ?_, ?_⟩
  · -- atoms: (5.13)
    intro z hz
    obtain ⟨hzs, hzb⟩ := hz
    set Sz : ℝ := ⨆ n : ℕ, |z n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) with hSz
    have hSz0 : 0 ≤ Sz := Real.iSup_nonneg fun n =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hw0 : 0 ≤ wnorm z := tsum_nonneg fun n =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hinn : innorm z = wnorm z + Sz := rfl
    have hzn : ∀ n : ℕ, 0 < n → |z n| ≤ Sz * (n : ℝ) ^ ((1 / 500 : ℝ)) := by
      intro n hn
      have h1 : |z n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) ≤ Sz :=
        le_ciSup (f := fun n : ℕ => |z n| * (n : ℝ) ^ (-(1 / 500 : ℝ))) hzb n
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have h2 : (n : ℝ) ^ (-(1 / 500 : ℝ)) * (n : ℝ) ^ ((1 / 500 : ℝ)) = 1 := by
        rw [← Real.rpow_add hnpos]; norm_num
      calc |z n| = |z n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) * (n : ℝ) ^ ((1 / 500 : ℝ)) := by
            rw [mul_assoc, h2, mul_one]
        _ ≤ Sz * (n : ℝ) ^ ((1 / 500 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hnpos.le _)
    set P : ℕ → Prop := fun n => ¬ ordinary (n : ℝ) with hP
    have hterm : ∀ n : ℕ, |z n| * Lstar Y n ≤ K * Y₁ * (|z n| * (n : ℝ) ^ (-κ)) +
        K * Y₂ * Sz * (if Y ≤ n ∧ P n then (n : ℝ) ^ (-(18277 / 25000 : ℝ)) else 0) := by
      intro n
      have hza := abs_nonneg (z n)
      have hA : 0 ≤ K * Y₁ * (|z n| * (n : ℝ) ^ (-κ)) :=
        mul_nonneg (mul_nonneg hK.le hY₁0) (mul_nonneg hza (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      have hB : 0 ≤ K * Y₂ * Sz *
          (if Y ≤ n ∧ P n then (n : ℝ) ^ (-(18277 / 25000 : ℝ)) else 0) := by
        apply mul_nonneg (mul_nonneg (mul_nonneg hK.le hY₂0) hSz0)
        split_ifs
        · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
        · exact le_rfl
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0
        have h00 : Lstar Y ((0 : ℕ) : ℝ) = 0 := by rw [Nat.cast_zero]; exact KernelAux.Lstar_zero Y
        rw [h00, mul_zero]
        exact add_nonneg hA hB
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
        have hb := (hW n hnpos).2.2
        calc |z n| * Lstar Y n ≤ |z n| * (K * Y₁ * (n : ℝ) ^ (-κ) +
              (if (Y : ℝ) ≤ n ∧ ¬ ordinary (n : ℝ) then
                K * Y₂ * (n : ℝ) ^ (-(18327 / 25000 : ℝ)) else 0)) :=
              mul_le_mul_of_nonneg_left hb hza
          _ ≤ _ := by
              by_cases hc : Y ≤ n ∧ P n
              · have hc' : (Y : ℝ) ≤ n ∧ ¬ ordinary (n : ℝ) := ⟨by exact_mod_cast hc.1, hc.2⟩
                rw [if_pos hc', if_pos hc]
                have e : (n : ℝ) ^ ((1 / 500 : ℝ)) * (n : ℝ) ^ (-(18327 / 25000 : ℝ)) =
                    (n : ℝ) ^ (-(18277 / 25000 : ℝ)) := by
                  rw [← Real.rpow_add hnpos]; norm_num
                have h3 : |z n| * (n : ℝ) ^ (-(18327 / 25000 : ℝ)) ≤
                    Sz * (n : ℝ) ^ (-(18277 / 25000 : ℝ)) := by
                  rw [← e, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right (hzn n hn) (Real.rpow_nonneg hnpos.le _)
                have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hK.le hY₂0)
                have e2 : |z n| * (K * Y₁ * (n : ℝ) ^ (-κ) +
                    K * Y₂ * (n : ℝ) ^ (-(18327 / 25000 : ℝ))) =
                    K * Y₁ * (|z n| * (n : ℝ) ^ (-κ)) +
                      K * Y₂ * (|z n| * (n : ℝ) ^ (-(18327 / 25000 : ℝ))) := by ring
                have e3 : K * Y₂ * Sz * (n : ℝ) ^ (-(18277 / 25000 : ℝ)) =
                    K * Y₂ * (Sz * (n : ℝ) ^ (-(18277 / 25000 : ℝ))) := by ring
                rw [e2, e3]
                linarith
              · have hc' : ¬ ((Y : ℝ) ≤ n ∧ ¬ ordinary (n : ℝ)) :=
                  fun h => hc ⟨by exact_mod_cast h.1, h.2⟩
                rw [if_neg hc', if_neg hc, add_zero, mul_zero, add_zero]
                exact le_of_eq (by ring)
    have hcount : ∀ i : ℕ, (((Finset.Icc (2 ^ i * Y) (2 ^ (i + 1) * Y)).filter P).card : ℝ) ≤
        CE * ((2 : ℝ) ^ i * Y) ^ (341 / 500 : ℝ) := by
      intro i
      have e1 : ⌈(2 : ℝ) ^ i * Y⌉₊ = 2 ^ i * Y := by
        rw [show (2 : ℝ) ^ i * Y = ((2 ^ i * Y : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
      have e2 : ⌊2 * ((2 : ℝ) ^ i * Y)⌋₊ = 2 ^ (i + 1) * Y := by
        rw [show 2 * ((2 : ℝ) ^ i * Y) = ((2 ^ (i + 1) * Y : ℕ) : ℝ) by push_cast; ring,
          Nat.floor_natCast]
      have := (hE _ (hXi i)).2
      rw [e1, e2] at this
      convert this
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, |z n| * Lstar Y n ≤
        K * (1 + CE * D₁ + CE * D₂) * Y₁ * innorm z := by
      intro N
      have hs1 : ∑ n ∈ Finset.range N, |z n| * (n : ℝ) ^ (-κ) ≤ wnorm z :=
        Summable.sum_le_tsum (Finset.range N)
          (fun n _ => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hzs
      have hs2 : ∑ n ∈ Finset.range N,
          (if Y ≤ n ∧ P n then (n : ℝ) ^ (-(18277 / 25000 : ℝ)) else 0) ≤ CE * D₁ := by
        rw [← Finset.sum_filter]
        exact KernelAux.dyadic_sum P hY1 (by norm_num) (by norm_num) hCE.le hcount N
      have hs2' := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (mul_nonneg hK.le hY₂0) hSz0)
      have hs1' := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hK.le hY₁0)
      calc ∑ n ∈ Finset.range N, |z n| * Lstar Y n
          ≤ ∑ n ∈ Finset.range N, (K * Y₁ * (|z n| * (n : ℝ) ^ (-κ)) +
              K * Y₂ * Sz * (if Y ≤ n ∧ P n then (n : ℝ) ^ (-(18277 / 25000 : ℝ)) else 0)) :=
            Finset.sum_le_sum fun n _ => hterm n
        _ = K * Y₁ * ∑ n ∈ Finset.range N, |z n| * (n : ℝ) ^ (-κ) +
              K * Y₂ * Sz * ∑ n ∈ Finset.range N,
                (if Y ≤ n ∧ P n then (n : ℝ) ^ (-(18277 / 25000 : ℝ)) else 0) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ K * Y₁ * wnorm z + K * Y₂ * Sz * (CE * D₁) := by linarith
        _ ≤ K * (1 + CE * D₁ + CE * D₂) * Y₁ * innorm z := by
            rw [hinn]
            exact KernelAux.final_ineq hK.le hY₂0 hYY hw0 hSz0 hCE.le hD₁0.le hD₁0.le hD₂0.le
              (by linarith)
    have hnn : ∀ n : ℕ, 0 ≤ |z n| * Lstar Y n :=
      fun n => mul_nonneg (abs_nonneg _) (KernelAux.Lstar_nonneg Y n)
    exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩
  · -- densities: (5.14)
    intro f hf
    obtain ⟨hfm, hfi, hfb⟩ := hf
    set Sf : ℝ := sSup ((fun y => y ^ (1 - κ) * |f y|) '' Set.Ioi 0) with hSf
    set If : ℝ := ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |f y| with hIf
    have hdn : dnorm f = If + Sf := rfl
    have hSf0 : 0 ≤ Sf :=
      le_trans (by positivity : (0 : ℝ) ≤ (1 : ℝ) ^ (1 - κ) * |f 1|)
        (le_csSup hfb ⟨1, Set.mem_Ioi.mpr one_pos, rfl⟩)
    have hIf0 : 0 ≤ If := setIntegral_nonneg measurableSet_Ioi fun y hy =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hy) _) (abs_nonneg _)
    have hfx : ∀ x : ℝ, 0 < x → |f x| ≤ Sf * x ^ (-(1 / 500 : ℝ)) := by
      intro x hx
      have h1 : x ^ (1 - κ) * |f x| ≤ Sf := le_csSup hfb ⟨x, hx, rfl⟩
      have h2 : x ^ (1 - κ) * x ^ (-(1 / 500 : ℝ)) = 1 := by
        rw [← Real.rpow_add hx]; norm_num [κ]
      calc |f x| = x ^ (1 - κ) * |f x| * x ^ (-(1 / 500 : ℝ)) := by
            rw [mul_comm (x ^ (1 - κ)), mul_assoc, h2, mul_one]
        _ ≤ Sf * x ^ (-(1 / 500 : ℝ)) := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx.le _)
    set E : Set ℝ := {x | ¬ ordinary x} with hEdef
    have hEm : MeasurableSet E := ordinary_measurable.compl
    have hEY : MeasurableSet (E ∩ Set.Ici (Y : ℝ)) := hEm.inter measurableSet_Ici
    obtain ⟨hEint, hEbd⟩ := KernelAux.dyadic_integral hEm hY1' (a := 18377 / 25000)
      (b := 341 / 500) (K := CE) (by norm_num) (by norm_num) hCE.le (fun i => (hE _ (hXi i)).1)
    have hEbd' : ∫ x in E ∩ Set.Ici (Y : ℝ), x ^ (-(18377 / 25000 : ℝ)) ≤ CE * D₂ := hEbd
    set ind : ℝ → ℝ := (E ∩ Set.Ici (Y : ℝ)).indicator (fun x => x ^ (-(18377 / 25000 : ℝ)))
      with hind
    have hind_int : Integrable ind := hEint.integrable_indicator hEY
    have hind_nn : ∀ x, 0 ≤ ind x := by
      intro x
      rw [hind]
      apply Set.indicator_nonneg
      intro y hy
      have : (Y : ℝ) ≤ y := hy.2
      exact Real.rpow_nonneg (by linarith) _
    have hind_le : ∫ x in Set.Ioi (0 : ℝ), ind x ≤ CE * D₂ := by
      calc ∫ x in Set.Ioi (0 : ℝ), ind x ≤ ∫ x, ind x :=
            setIntegral_le_integral hind_int (Eventually.of_forall hind_nn)
        _ = ∫ x in E ∩ Set.Ici (Y : ℝ), x ^ (-(18377 / 25000 : ℝ)) := by
            rw [hind]; exact integral_indicator hEY
        _ ≤ CE * D₂ := hEbd'
    have hGint : IntegrableOn
        (fun x => K * Y₁ * (x ^ (-κ) * |f x|) + K * Y₂ * Sf * ind x) (Set.Ioi 0) :=
      (hfi.const_mul (K * Y₁)).add (hind_int.integrableOn.const_mul (K * Y₂ * Sf))
    have hFG : ∀ x ∈ Set.Ioi (0 : ℝ),
        |f x| * Lstar Y x ≤ K * Y₁ * (x ^ (-κ) * |f x|) + K * Y₂ * Sf * ind x := by
      intro x hx
      have hx0 : 0 < x := hx
      have hb := (hW x hx0).2.2
      have hfa := abs_nonneg (f x)
      calc |f x| * Lstar Y x ≤ |f x| * (K * Y₁ * x ^ (-κ) +
            (if (Y : ℝ) ≤ x ∧ ¬ ordinary x then
              K * Y₂ * x ^ (-(18327 / 25000 : ℝ)) else 0)) :=
            mul_le_mul_of_nonneg_left hb hfa
        _ ≤ K * Y₁ * (x ^ (-κ) * |f x|) + K * Y₂ * Sf * ind x := by
            by_cases hc : (Y : ℝ) ≤ x ∧ ¬ ordinary x
            · have hmem : x ∈ E ∩ Set.Ici (Y : ℝ) := ⟨hc.2, hc.1⟩
              rw [if_pos hc]
              have hi : ind x = x ^ (-(18377 / 25000 : ℝ)) := by
                rw [hind, Set.indicator_of_mem hmem]
              rw [hi]
              have e : x ^ (-(1 / 500 : ℝ)) * x ^ (-(18327 / 25000 : ℝ)) =
                  x ^ (-(18377 / 25000 : ℝ)) := by
                rw [← Real.rpow_add hx0]; norm_num
              have h3 : |f x| * x ^ (-(18327 / 25000 : ℝ)) ≤ Sf * x ^ (-(18377 / 25000 : ℝ)) := by
                rw [← e, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (hfx x hx0) (Real.rpow_nonneg hx0.le _)
              have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hK.le hY₂0)
              have e2 : |f x| * (K * Y₁ * x ^ (-κ) + K * Y₂ * x ^ (-(18327 / 25000 : ℝ))) =
                  K * Y₁ * (x ^ (-κ) * |f x|) + K * Y₂ * (|f x| * x ^ (-(18327 / 25000 : ℝ))) := by
                ring
              have e3 : K * Y₂ * Sf * x ^ (-(18377 / 25000 : ℝ)) =
                  K * Y₂ * (Sf * x ^ (-(18377 / 25000 : ℝ))) := by ring
              rw [e2, e3]
              linarith
            · rw [if_neg hc, add_zero]
              have h5 : 0 ≤ K * Y₂ * Sf * ind x :=
                mul_nonneg (mul_nonneg (mul_nonneg hK.le hY₂0) hSf0) (hind_nn x)
              have e2 : |f x| * (K * Y₁ * x ^ (-κ)) = K * Y₁ * (x ^ (-κ) * |f x|) := by ring
              rw [e2]
              linarith
    have hLm : Measurable (Lstar Y) := KernelAux.Lstar_measurable fun x hx => (hW x hx).2.1
    have hFm : AEStronglyMeasurable (fun x => |f x| * Lstar Y x) (volume.restrict (Set.Ioi 0)) :=
      (hfm.abs.mul hLm).aestronglyMeasurable
    have hFint : IntegrableOn (fun x => |f x| * Lstar Y x) (Set.Ioi 0) :=
      Integrable.mono' hGint hFm ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
            (KernelAux.Lstar_nonneg Y x))]
          exact hFG x hx))
    refine ⟨hFint, ?_⟩
    have hmain : ∫ x in Set.Ioi (0 : ℝ), |f x| * Lstar Y x ≤
        K * Y₁ * If + K * Y₂ * Sf * (CE * D₂) := by
      have hKS : 0 ≤ K * Y₂ * Sf := mul_nonneg (mul_nonneg hK.le hY₂0) hSf0
      calc ∫ x in Set.Ioi (0 : ℝ), |f x| * Lstar Y x
          ≤ ∫ x in Set.Ioi (0 : ℝ), (K * Y₁ * (x ^ (-κ) * |f x|) + K * Y₂ * Sf * ind x) :=
            setIntegral_mono_on hFint hGint measurableSet_Ioi hFG
        _ = K * Y₁ * If + K * Y₂ * Sf * ∫ x in Set.Ioi (0 : ℝ), ind x := by
            rw [integral_add (hfi.const_mul _) (hind_int.integrableOn.const_mul _),
              integral_const_mul, integral_const_mul]
        _ ≤ K * Y₁ * If + K * Y₂ * Sf * (CE * D₂) := by
            have := mul_le_mul_of_nonneg_left hind_le hKS
            linarith
    rw [hdn]
    exact hmain.trans (KernelAux.final_ineq hK.le hY₂0 hYY hIf0 hSf0 hCE.le hD₂0.le hD₁0.le
      hD₂0.le (by linarith))

end SF
