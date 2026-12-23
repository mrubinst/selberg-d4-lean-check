import SelbergFPRS.Kernel.Lstar

/-!
# The weight of Lemma 5.2 and measurability of `x ↦ ‖L_x‖_*`

From (5.5): for `0 < x < Y`, `‖L_x‖_* ≤ K Y^{-0.996} x^{-κ}`; for ordinary `x ≥ Y`, the exponent
`0.996 - m(1-θ₁) = -0.01856` of (5.12) is negative and the same bound holds; for exceptional
`x ≥ Y` we keep `‖L_x‖_* ≤ K Y^{-1.992} x^{-0.73308}` (exponent `0.26492 - κ` of (5.12)).
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF
namespace KernelAux

/-- Lemma 5.1 rewritten as the weight used in Lemma 5.2. -/
theorem lstar_weight : ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℕ in atTop, ∀ x : ℝ, 0 < x →
    IntegrableOn (fun y => y ^ (-κ) * |Lx Y x y|) (Set.Ioi 0) ∧
    BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|) ∧
    Lstar Y x ≤ K * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * x ^ (-κ) +
      (if (Y : ℝ) ≤ x ∧ ¬ ordinary x then
        K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * x ^ (-(18327 / 25000 : ℝ)) else 0) := by
  obtain ⟨K, hK, hev⟩ := lstar_bound
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with Y hB hY1
  intro x hx
  obtain ⟨hη0, hη1, hint, hsup, hL⟩ := hB x hx
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hY1' : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  have hbdd : BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|) := by
    refine ⟨K / (Y : ℝ) ^ 2 * etaK Y x ^ ((3 : ℝ) / 2) *
      (2 * π * x ^ ((1 : ℝ) / 4) / Y * etaK Y x) ^ (-(1 / 125 : ℝ)), ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hsup y.1 y.2
  refine ⟨hint, hbdd, hL.trans ?_⟩
  set η := etaK Y x with hηdef
  set c₀ : ℝ := 2 * π * x ^ ((1 : ℝ) / 4) / Y with hc₀def
  have key : K / (Y : ℝ) ^ 2 * η ^ ((3 : ℝ) / 2) * (c₀ * η) ^ (-(1 / 125 : ℝ)) ≤
      K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * x ^ (-(1 / 500 : ℝ)) * η ^ ((373 : ℝ) / 250) := by
    have hc₀ : 0 < c₀ := by rw [hc₀def]; positivity
    have hx4 : 0 < x ^ ((1 : ℝ) / 4) / Y := by positivity
    have e1 : (c₀ * η) ^ (-(1 / 125 : ℝ)) = c₀ ^ (-(1 / 125 : ℝ)) * η ^ (-(1 / 125 : ℝ)) :=
      Real.mul_rpow hc₀.le hη0.le
    have e2 : η ^ ((3 : ℝ) / 2) * η ^ (-(1 / 125 : ℝ)) = η ^ ((373 : ℝ) / 250) := by
      rw [← Real.rpow_add hη0]; norm_num
    have b1 : c₀ ^ (-(1 / 125 : ℝ)) ≤ (x ^ ((1 : ℝ) / 4) / Y) ^ (-(1 / 125 : ℝ)) := by
      apply Real.rpow_le_rpow_of_nonpos hx4 _ (by norm_num)
      have : 1 ≤ 2 * π := by linarith [pi_gt_three]
      calc x ^ ((1 : ℝ) / 4) / Y = 1 * (x ^ ((1 : ℝ) / 4) / Y) := by ring
        _ ≤ 2 * π * (x ^ ((1 : ℝ) / 4) / Y) := mul_le_mul_of_nonneg_right this hx4.le
        _ = c₀ := by rw [hc₀def]; ring
    have e3 : (x ^ ((1 : ℝ) / 4) / Y) ^ (-(1 / 125 : ℝ)) =
        x ^ (-(1 / 500 : ℝ)) * (Y : ℝ) ^ ((1 : ℝ) / 125) := by
      rw [Real.div_rpow (Real.rpow_nonneg hx.le _) hYpos.le, ← Real.rpow_mul hx.le,
        Real.rpow_neg hYpos.le, div_inv_eq_mul]
      norm_num
    have e4 : K / (Y : ℝ) ^ 2 * (Y : ℝ) ^ ((1 : ℝ) / 125) = K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) := by
      rw [show (-(249 / 125 : ℝ)) = (1 / 125) + (-2) by norm_num, Real.rpow_add hYpos,
        Real.rpow_neg hYpos.le, Real.rpow_two]
      ring
    have hnn : 0 ≤ K / (Y : ℝ) ^ 2 * η ^ ((373 : ℝ) / 250) := by
      have := Real.rpow_nonneg hη0.le ((373 : ℝ) / 250); positivity
    calc K / (Y : ℝ) ^ 2 * η ^ ((3 : ℝ) / 2) * (c₀ * η) ^ (-(1 / 125 : ℝ))
        = K / (Y : ℝ) ^ 2 * (η ^ ((3 : ℝ) / 2) * η ^ (-(1 / 125 : ℝ))) *
            c₀ ^ (-(1 / 125 : ℝ)) := by rw [e1]; ring
      _ = K / (Y : ℝ) ^ 2 * η ^ ((373 : ℝ) / 250) * c₀ ^ (-(1 / 125 : ℝ)) := by rw [e2]
      _ ≤ K / (Y : ℝ) ^ 2 * η ^ ((373 : ℝ) / 250) *
            (x ^ (-(1 / 500 : ℝ)) * (Y : ℝ) ^ ((1 : ℝ) / 125)) :=
          mul_le_mul_of_nonneg_left (b1.trans_eq e3) hnn
      _ = (K / (Y : ℝ) ^ 2 * (Y : ℝ) ^ ((1 : ℝ) / 125)) * x ^ (-(1 / 500 : ℝ)) *
            η ^ ((373 : ℝ) / 250) := by ring
      _ = _ := by rw [e4]
  refine key.trans ?_
  have hxκ : 0 ≤ x ^ (-κ) := Real.rpow_nonneg hx.le _
  by_cases hxY : x < Y
  · have heta : η = 1 := by simp [hηdef, etaK, hxY]
    have hcond : ¬ ((Y : ℝ) ≤ x ∧ ¬ ordinary x) := fun h => absurd h.1 (not_le.mpr hxY)
    rw [if_neg hcond, add_zero, heta, Real.one_rpow, mul_one]
    have e5 : x ^ (-(1 / 500 : ℝ)) = x ^ (-κ) * x ^ ((249 : ℝ) / 250) := by
      rw [← Real.rpow_add hx]; norm_num [κ]
    have e6 : (Y : ℝ) ^ (-(249 / 125 : ℝ)) * (Y : ℝ) ^ ((249 : ℝ) / 250) =
        (Y : ℝ) ^ (-(249 / 250 : ℝ)) := by
      rw [← Real.rpow_add hYpos]; norm_num
    have b : x ^ ((249 : ℝ) / 250) ≤ (Y : ℝ) ^ ((249 : ℝ) / 250) :=
      Real.rpow_le_rpow hx.le hxY.le (by norm_num)
    have h0 : 0 ≤ K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * x ^ (-κ) := by
      have := Real.rpow_nonneg hYpos.le (-(249 / 125 : ℝ)); positivity
    rw [e5, ← e6]
    calc K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * (x ^ (-κ) * x ^ ((249 : ℝ) / 250))
        = (K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * x ^ (-κ)) * x ^ ((249 : ℝ) / 250) := by ring
      _ ≤ (K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * x ^ (-κ)) * (Y : ℝ) ^ ((249 : ℝ) / 250) :=
          mul_le_mul_of_nonneg_left b h0
      _ = K * ((Y : ℝ) ^ (-(249 / 125 : ℝ)) * (Y : ℝ) ^ ((249 : ℝ) / 250)) * x ^ (-κ) := by ring
  · have hxY' : (Y : ℝ) ≤ x := not_lt.mp hxY
    have hx1 : 1 ≤ x := le_trans hY1' hxY'
    have heta : η = x ^ (thE x - 1) := by
      rw [hηdef, etaK, if_neg hxY, hl, Real.rpow_sub_one hx.ne']
    have e7 : x ^ (-(1 / 500 : ℝ)) * η ^ ((373 : ℝ) / 250) =
        x ^ (-(1 / 500 : ℝ) + (thE x - 1) * (373 / 250)) := by
      rw [heta, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    have hreg : K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * x ^ (-(1 / 500 : ℝ)) * η ^ ((373 : ℝ) / 250) =
        K * (Y : ℝ) ^ (-(249 / 125 : ℝ)) * x ^ (-(1 / 500 : ℝ) + (thE x - 1) * (373 / 250)) := by
      rw [← e7]; ring
    rw [hreg]
    have hT1 : 0 ≤ K * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * x ^ (-κ) := by
      have := Real.rpow_nonneg hYpos.le (-(249 / 250 : ℝ)); positivity
    by_cases hord : ordinary x
    · have hth : thE x = θ₁ := by simp [thE, hord]
      have hcond : ¬ ((Y : ℝ) ≤ x ∧ ¬ ordinary x) := fun h => h.2 hord
      rw [if_neg hcond, add_zero, hth]
      have b1 : x ^ (-(1 / 500 : ℝ) + (θ₁ - 1) * (373 / 250)) ≤ x ^ (-κ) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [θ₁, κ])
      have b2 : (Y : ℝ) ^ (-(249 / 125 : ℝ)) ≤ (Y : ℝ) ^ (-(249 / 250 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hY1' (by norm_num)
      exact mul_le_mul (mul_le_mul_of_nonneg_left b2 hK.le) b1 (Real.rpow_nonneg hx.le _)
        (mul_nonneg hK.le (Real.rpow_nonneg hYpos.le _))
    · have hth : thE x = θ₂ := by simp [thE, hord]
      have hcond : (Y : ℝ) ≤ x ∧ ¬ ordinary x := ⟨hxY', hord⟩
      rw [if_pos hcond, hth,
        show -(1 / 500 : ℝ) + (θ₂ - 1) * (373 / 250) = -(18327 / 25000) by norm_num [θ₂]]
      linarith

/-- A supremum over `(0, ∞)` of a continuous function is a supremum over the positive
rationals. -/
lemma iSup_Ioi_eq_rat {g : ℝ → ℝ} (hg : Continuous g)
    (hb : BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => g y)) :
    (⨆ y : Set.Ioi (0 : ℝ), g y) = ⨆ q : {q : ℚ // 0 < q}, g q := by
  have : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, one_pos⟩⟩
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
  have hbQ : BddAbove (Set.range fun q : {q : ℚ // 0 < q} => g q) := by
    obtain ⟨M, hM⟩ := hb
    refine ⟨M, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hM ⟨⟨(q : ℝ), Set.mem_Ioi.mpr (by exact_mod_cast q.2)⟩, rfl⟩
  apply le_antisymm
  · apply ciSup_le
    intro y
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have hev : ∀ᶠ z in nhds (y : ℝ), (⨆ q : {q : ℚ // 0 < q}, g q) < g z ∧ 0 < z :=
      ((hg.tendsto (y : ℝ)).eventually (lt_mem_nhds hlt)).and (lt_mem_nhds y.2)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (y : ℝ) < y + ε by linarith)
    have hd : dist (q : ℝ) y < ε := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    obtain ⟨h1, h2⟩ := hball hd
    have h3 : g q ≤ ⨆ q : {q : ℚ // 0 < q}, g q :=
      le_ciSup (f := fun q : {q : ℚ // 0 < q} => g q) hbQ ⟨q, by exact_mod_cast h2⟩
    linarith
  · apply ciSup_le
    intro q
    exact le_ciSup (f := fun y : Set.Ioi (0 : ℝ) => g y) hb
      ⟨(q : ℝ), Set.mem_Ioi.mpr (by exact_mod_cast q.2)⟩

/-- Measurability of `x ↦ ‖L_x‖_*` (needed to integrate it against densities). -/
theorem Lstar_measurable {Y : ℕ}
    (hb : ∀ x : ℝ, 0 < x →
      BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|)) :
    Measurable (Lstar Y) := by
  have hm : Measurable fun q : ℝ × ℝ => q.2 ^ (-κ) * |Lx Y q.1 q.2| :=
    (measurable_snd.pow_const _).mul (Lx_measurable' Y).abs
  have hI : Measurable fun x : ℝ => ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lx Y x y| :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi 0))).measurable
  have hb' : ∀ x : ℝ,
      BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|) := by
    intro x
    by_cases hx : 0 < x
    · exact hb x hx
    · refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      simp [Lx, not_lt.mp hx]
  have hS : (fun x => ⨆ y : Set.Ioi (0 : ℝ), (y : ℝ) ^ (1 - κ) * |Lx Y x y|) =
      fun x => ⨆ q : {q : ℚ // 0 < q}, ((q : ℚ) : ℝ) ^ (1 - κ) * |Lx Y x (q : ℚ)| := by
    funext x
    exact iSup_Ioi_eq_rat (g := fun y => y ^ (1 - κ) * |Lx Y x y|)
      ((continuous_id.rpow_const fun _ => Or.inr (by norm_num [κ])).mul
        (Lx_continuous Y x).abs) (hb' x)
  have hS' : Measurable fun x => ⨆ y : Set.Ioi (0 : ℝ), (y : ℝ) ^ (1 - κ) * |Lx Y x y| := by
    rw [hS]
    exact Measurable.iSup fun q => measurable_const.mul
      ((Lx_measurable' Y).comp (measurable_id.prodMk measurable_const)).abs
  unfold Lstar
  exact hI.add hS'

end KernelAux
end SF
