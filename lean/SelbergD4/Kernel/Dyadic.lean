import Mathlib

/-!
# Dyadic summation over the exceptional set ((5.13), (5.14))

If a set has at most `K X^b` points (or measure `≤ K X^b`) in each `[X, 2X]`, `X = 2^i Y`, then
`∑ n^{-a}` (or `∫ x^{-a}`) over it beyond `Y` is `≤ K/(1 - 2^{b-a})` for `b < a`.
-/

noncomputable section
open Real Filter MeasureTheory

namespace SD4
namespace KernelAux

lemma two_rpow_facts {a b : ℝ} (hab : b < a) : 0 < (2 : ℝ) ^ (b - a) ∧ (2 : ℝ) ^ (b - a) < 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)⟩

/-- `X^{b-a} ≤ (2^{b-a})^i` for `X = 2^i Y`, `Y ≥ 1`, `b ≤ a`. -/
lemma block_pow_le {a b : ℝ} (hab : b ≤ a) {Y : ℝ} (hY : 1 ≤ Y) (i : ℕ) :
    ((2 : ℝ) ^ i * Y) ^ (b - a) ≤ ((2 : ℝ) ^ (b - a)) ^ i := by
  rw [Real.mul_rpow (by positivity) (by linarith)]
  have h1 : ((2 : ℝ) ^ i) ^ (b - a) = ((2 : ℝ) ^ (b - a)) ^ i := by
    rw [← Real.rpow_natCast 2 i, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [h1]
  have h2 : Y ^ (b - a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by linarith)
  have h3 : 0 ≤ ((2 : ℝ) ^ (b - a)) ^ i := by positivity
  calc ((2 : ℝ) ^ (b - a)) ^ i * Y ^ (b - a) ≤ ((2 : ℝ) ^ (b - a)) ^ i * 1 :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = _ := mul_one _

lemma geom_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne]
  have : 0 ≤ r ^ N := pow_nonneg h0 N
  rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
    rw [← neg_sub 1 (r ^ N), ← neg_sub 1 r, neg_div_neg_eq]]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- (5.13) summed over the dyadic blocks. -/
lemma dyadic_sum (P : ℕ → Prop) [DecidablePred P] {Y : ℕ} (hY : 1 ≤ Y) {a b K : ℝ}
    (ha : 0 ≤ a) (hab : b < a) (hK : 0 ≤ K)
    (hcount : ∀ i : ℕ, (((Finset.Icc (2 ^ i * Y) (2 ^ (i + 1) * Y)).filter P).card : ℝ) ≤
      K * ((2 : ℝ) ^ i * Y) ^ b)
    (N : ℕ) :
    ∑ n ∈ (Finset.range N).filter (fun n => Y ≤ n ∧ P n), (n : ℝ) ^ (-a) ≤
      K * (1 / (1 - 2 ^ (b - a))) := by
  obtain ⟨hr0, hr1⟩ := two_rpow_facts hab
  set r := (2 : ℝ) ^ (b - a) with hr
  set s := (Finset.range N).filter (fun n => Y ≤ n ∧ P n) with hs
  set B : ℕ → Finset ℕ := fun i => (Finset.Icc (2 ^ i * Y) (2 ^ (i + 1) * Y)).filter P with hB
  have hY0 : 0 < Y := hY
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hcover : ∀ n ∈ s, ∃ i ∈ Finset.range N, n ∈ B i := by
    intro n hn
    simp only [hs, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hYn, hPn⟩ := hn
    have hq : n / Y ≠ 0 := (Nat.div_pos hYn hY0).ne'
    refine ⟨Nat.log 2 (n / Y), ?_, ?_⟩
    · have h1 := Nat.lt_two_pow_self (n := Nat.log 2 (n / Y))
      have h2 := Nat.pow_log_le_self 2 hq
      have h3 := Nat.div_le_self n Y
      simp only [Finset.mem_range]
      omega
    · simp only [hB, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hPn⟩
      · calc 2 ^ Nat.log 2 (n / Y) * Y ≤ (n / Y) * Y :=
            Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 hq)
          _ ≤ n := Nat.div_mul_le_self n Y
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n / Y)
        exact ((Nat.div_lt_iff_lt_mul hY0).mp this).le
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-a) := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  calc ∑ n ∈ s, (n : ℝ) ^ (-a)
      ≤ ∑ n ∈ s, ∑ i ∈ Finset.range N, (if n ∈ B i then (n : ℝ) ^ (-a) else 0) := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨i, hi, hni⟩ := hcover n hn
        have := Finset.single_le_sum (f := fun i => if n ∈ B i then (n : ℝ) ^ (-a) else 0)
          (fun j _ => by split_ifs; exacts [hnn n, le_rfl]) hi
        simpa [hni] using this
    _ = ∑ i ∈ Finset.range N, ∑ n ∈ s, (if n ∈ B i then (n : ℝ) ^ (-a) else 0) :=
        Finset.sum_comm
    _ ≤ ∑ i ∈ Finset.range N, K * r ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have hX : (0 : ℝ) < (2 : ℝ) ^ i * Y := by positivity
        rw [← Finset.sum_filter]
        calc ∑ n ∈ s.filter (fun n => n ∈ B i), (n : ℝ) ^ (-a)
            ≤ ∑ n ∈ B i, (n : ℝ) ^ (-a) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn => (Finset.mem_filter.mp hn).2) (fun n _ _ => hnn n)
          _ ≤ ∑ n ∈ B i, ((2 : ℝ) ^ i * Y) ^ (-a) := by
              apply Finset.sum_le_sum
              intro n hn
              have hn' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
              have : (2 : ℝ) ^ i * Y ≤ (n : ℝ) := by exact_mod_cast hn'
              exact Real.rpow_le_rpow_of_nonpos hX this (by linarith)
          _ = ((B i).card : ℝ) * ((2 : ℝ) ^ i * Y) ^ (-a) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K * ((2 : ℝ) ^ i * Y) ^ b) * ((2 : ℝ) ^ i * Y) ^ (-a) :=
              mul_le_mul_of_nonneg_right (hcount i) (Real.rpow_nonneg hX.le _)
          _ = K * ((2 : ℝ) ^ i * Y) ^ (b - a) := by
              rw [mul_assoc, ← Real.rpow_add hX, ← sub_eq_add_neg]
          _ ≤ K * r ^ i := mul_le_mul_of_nonneg_left (block_pow_le hab.le hYr i) hK
    _ = K * ∑ i ∈ Finset.range N, r ^ i := by rw [Finset.mul_sum]
    _ ≤ K * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (geom_le hr0.le hr1 N) hK

/-- (5.14) integrated over the dyadic blocks. -/
lemma dyadic_integral {S : Set ℝ} (hS : MeasurableSet S) {Y : ℝ} (hY : 1 ≤ Y) {a b K : ℝ}
    (ha : 0 ≤ a) (hab : b < a) (hK : 0 ≤ K)
    (hvol : ∀ i : ℕ, volume (S ∩ Set.Icc ((2 : ℝ) ^ i * Y) (2 * ((2 : ℝ) ^ i * Y))) ≤
      ENNReal.ofReal (K * ((2 : ℝ) ^ i * Y) ^ b)) :
    IntegrableOn (fun x : ℝ => x ^ (-a)) (S ∩ Set.Ici Y) ∧
    ∫ x in S ∩ Set.Ici Y, x ^ (-a) ≤ K * (1 / (1 - 2 ^ (b - a))) := by
  obtain ⟨hr0, hr1⟩ := two_rpow_facts hab
  set r := (2 : ℝ) ^ (b - a) with hr
  have hY0 : 0 < Y := by linarith
  set Bs : ℕ → Set ℝ := fun i => S ∩ Set.Icc ((2 : ℝ) ^ i * Y) (2 * ((2 : ℝ) ^ i * Y)) with hBs
  have hsub : S ∩ Set.Ici Y ⊆ ⋃ i, Bs i := by
    rintro x ⟨hxS, hxY⟩
    have hxY' : Y ≤ x := hxY
    have h1 : 1 ≤ x / Y := by rw [le_div_iff₀ hY0]; linarith
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
    refine Set.mem_iUnion.mpr ⟨n, hxS, ?_, ?_⟩
    · rw [le_div_iff₀ hY0] at hn1; linarith
    · rw [div_lt_iff₀ hY0, pow_succ] at hn2; linarith
  have hmeas : MeasurableSet (S ∩ Set.Ici Y) := hS.inter measurableSet_Ici
  have hnn : ∀ x ∈ S ∩ Set.Ici Y, 0 ≤ x ^ (-a) := by
    intro x hx
    have : Y ≤ x := hx.2
    exact Real.rpow_nonneg (by linarith) _
  have hKr : 0 ≤ K * (1 / (1 - r)) := mul_nonneg hK (div_nonneg zero_le_one (by linarith))
  have hL : ∫⁻ x in S ∩ Set.Ici Y, ENNReal.ofReal (x ^ (-a)) ≤ ENNReal.ofReal (K * (1 / (1 - r))) := by
    calc ∫⁻ x in S ∩ Set.Ici Y, ENNReal.ofReal (x ^ (-a))
        ≤ ∫⁻ x in ⋃ i, Bs i, ENNReal.ofReal (x ^ (-a)) := lintegral_mono_set hsub
      _ ≤ ∑' i, ∫⁻ x in Bs i, ENNReal.ofReal (x ^ (-a)) := lintegral_iUnion_le _ _
      _ ≤ ∑' i : ℕ, ENNReal.ofReal (K * r ^ i) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          have hX : (0 : ℝ) < (2 : ℝ) ^ i * Y := by positivity
          calc ∫⁻ x in Bs i, ENNReal.ofReal (x ^ (-a))
              ≤ ∫⁻ x in Bs i, ENNReal.ofReal (((2 : ℝ) ^ i * Y) ^ (-a)) := by
                refine setLIntegral_mono measurable_const fun x hx => ENNReal.ofReal_le_ofReal ?_
                exact Real.rpow_le_rpow_of_nonpos hX hx.2.1 (by linarith)
            _ = ENNReal.ofReal (((2 : ℝ) ^ i * Y) ^ (-a)) * volume (Bs i) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (((2 : ℝ) ^ i * Y) ^ (-a)) *
                  ENNReal.ofReal (K * ((2 : ℝ) ^ i * Y) ^ b) := mul_le_mul_of_nonneg_left (hvol i) (by simp)
            _ = ENNReal.ofReal (((2 : ℝ) ^ i * Y) ^ (-a) * (K * ((2 : ℝ) ^ i * Y) ^ b)) :=
                (ENNReal.ofReal_mul (Real.rpow_nonneg hX.le _)).symm
            _ ≤ ENNReal.ofReal (K * r ^ i) := by
                apply ENNReal.ofReal_le_ofReal
                have : ((2 : ℝ) ^ i * Y) ^ (-a) * (K * ((2 : ℝ) ^ i * Y) ^ b) =
                    K * ((2 : ℝ) ^ i * Y) ^ (b - a) := by
                  rw [sub_eq_add_neg, Real.rpow_add hX]; ring
                rw [this]
                exact mul_le_mul_of_nonneg_left (block_pow_le hab.le hY i) hK
      _ = ENNReal.ofReal (∑' i : ℕ, K * r ^ i) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
            ((summable_geometric_of_lt_one hr0.le hr1).mul_left K)).symm
      _ = ENNReal.ofReal (K * (1 / (1 - r))) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1, one_div]
  have hm : AEStronglyMeasurable (fun x : ℝ => x ^ (-a)) (volume.restrict (S ∩ Set.Ici Y)) :=
    (measurable_id.pow_const _).aestronglyMeasurable
  have hnn' : 0 ≤ᵐ[volume.restrict (S ∩ Set.Ici Y)] fun x : ℝ => x ^ (-a) :=
    ae_restrict_of_forall_mem hmeas hnn
  have hint : IntegrableOn (fun x : ℝ => x ^ (-a)) (S ∩ Set.Ici Y) :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hnn').mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn' hm]
  exact ENNReal.toReal_le_of_le_ofReal hKr hL

end KernelAux
end SD4
