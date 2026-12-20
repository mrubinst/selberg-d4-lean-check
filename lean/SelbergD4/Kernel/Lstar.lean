import SelbergD4.Kernel.Pointwise

/-!
# Lemma 5.1: the bound (5.5) for `‖L_x‖_*`

From the pointwise bound (5.7) we split the integral (5.8)–(5.9) at the crossover point
`y₀ = (c₀ η)^{-4}`, where `v = c₀ y^{1/4} = 1/η` (`c₀ = 2π x^{1/4}/Y`). This gives
`‖L_x‖_* ≤ K Y^{-2} η^{3/2} (c₀ η)^{-1/125}`, which is (5.5). We then rewrite it as the weight
used in Lemma 5.2: `‖L_x‖_* ≤ K Y^{-0.996} x^{-κ}` except at exceptional `x ≥ Y`, where
`‖L_x‖_* ≤ K Y^{-1.992} x^{-0.73308}` ((5.12)). We also prove that `x ↦ ‖L_x‖_*` is measurable.
-/

noncomputable section
open Real Filter MeasureTheory

namespace SD4
namespace KernelAux

/-- The integral (5.8)–(5.9) and the supremum, split at `y₀`, for a profile bounded by `A` on
`(0, y₀]` and by `c y^{-3/8}` beyond. -/
lemma profile {F : ℝ → ℝ} {y₀ A c : ℝ} (hy₀ : 0 < y₀) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hF : Measurable F)
    (h1 : ∀ y ∈ Set.Ioc 0 y₀, |F y| ≤ A) (h2 : ∀ y ∈ Set.Ioi y₀, |F y| ≤ c * y ^ (-(3 / 8 : ℝ))) :
    IntegrableOn (fun y => y ^ (-κ) * |F y|) (Set.Ioi 0) ∧
    ∫ y in Set.Ioi 0, y ^ (-κ) * |F y| ≤
      A * (y₀ ^ (1 - κ) / (1 - κ)) + c * (y₀ ^ (1 - κ - 3 / 8) / (κ + 3 / 8 - 1)) ∧
    ∀ y : ℝ, 0 < y → y ^ (1 - κ) * |F y| ≤ A * y₀ ^ (1 - κ) + c * y₀ ^ (1 - κ - 3 / 8) := by
  have hκ1 : -1 < -κ := by norm_num [κ]
  have hκ2 : -κ - 3 / 8 < -1 := by norm_num [κ]
  set g : ℝ → ℝ := fun y => y ^ (-κ) * |F y| with hgdef
  have hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
    ((measurable_id.pow_const _).mul hF.abs).aestronglyMeasurable
  have g1 : ∀ y ∈ Set.Ioc 0 y₀, ‖g y‖ ≤ A * y ^ (-κ) := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hp : 0 ≤ y ^ (-κ) := Real.rpow_nonneg hy0.le _
    rw [Real.norm_eq_abs, hgdef, abs_mul, abs_abs, abs_of_nonneg hp, mul_comm A]
    exact mul_le_mul_of_nonneg_left (h1 y hy) hp
  have g2 : ∀ y ∈ Set.Ioi y₀, ‖g y‖ ≤ c * y ^ (-κ - 3 / 8) := by
    intro y hy
    have hy0 : 0 < y := lt_trans hy₀ hy
    have hp : 0 ≤ y ^ (-κ) := Real.rpow_nonneg hy0.le _
    rw [Real.norm_eq_abs, hgdef, abs_mul, abs_abs, abs_of_nonneg hp,
      show -κ - 3 / 8 = -κ + (-(3 / 8 : ℝ)) by ring, Real.rpow_add hy0]
    calc y ^ (-κ) * |F y| ≤ y ^ (-κ) * (c * y ^ (-(3 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h2 y hy) hp
      _ = c * (y ^ (-κ) * y ^ (-(3 / 8 : ℝ))) := by ring
  have iA : IntegrableOn (fun y : ℝ => y ^ (-κ)) (Set.Ioc 0 y₀) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy₀.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hκ1)
  have iC : IntegrableOn (fun y : ℝ => y ^ (-κ - 3 / 8)) (Set.Ioi y₀) :=
    integrableOn_Ioi_rpow_of_lt hκ2 hy₀
  have hgA : IntegrableOn g (Set.Ioc 0 y₀) :=
    Integrable.mono' (iA.const_mul A) (hg.mono_set Set.Ioc_subset_Ioi_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall g1))
  have hgC : IntegrableOn g (Set.Ioi y₀) :=
    Integrable.mono' (iC.const_mul c) (hg.mono_set (Set.Ioi_subset_Ioi hy₀.le))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall g2))
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc 0 y₀ ∪ Set.Ioi y₀ := (Set.Ioc_union_Ioi_eq_Ioi hy₀.le).symm
  have hint : IntegrableOn g (Set.Ioi 0) := by rw [hU]; exact hgA.union hgC
  have hsup : ∀ y : ℝ, 0 < y → y ^ (1 - κ) * |F y| ≤ A * y₀ ^ (1 - κ) + c * y₀ ^ (1 - κ - 3 / 8) := by
    intro y hy
    have hp : 0 ≤ y ^ (1 - κ) := Real.rpow_nonneg hy.le _
    have hA' : 0 ≤ A * y₀ ^ (1 - κ) := mul_nonneg hA (Real.rpow_nonneg hy₀.le _)
    have hc' : 0 ≤ c * y₀ ^ (1 - κ - 3 / 8) := mul_nonneg hc (Real.rpow_nonneg hy₀.le _)
    rcases le_or_gt y y₀ with hle | hlt
    · have := h1 y ⟨hy, hle⟩
      calc y ^ (1 - κ) * |F y| ≤ y₀ ^ (1 - κ) * A :=
            mul_le_mul (Real.rpow_le_rpow hy.le hle (by norm_num [κ])) this (abs_nonneg _)
              (Real.rpow_nonneg hy₀.le _)
        _ ≤ A * y₀ ^ (1 - κ) + c * y₀ ^ (1 - κ - 3 / 8) := by linarith
    · have := h2 y hlt
      calc y ^ (1 - κ) * |F y| ≤ y ^ (1 - κ) * (c * y ^ (-(3 / 8 : ℝ))) :=
            mul_le_mul_of_nonneg_left this hp
        _ = c * y ^ (1 - κ - 3 / 8) := by
            rw [show 1 - κ - 3 / 8 = (1 - κ) + (-(3 / 8 : ℝ)) by ring, Real.rpow_add hy]; ring
        _ ≤ c * y₀ ^ (1 - κ - 3 / 8) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos hy₀ hlt.le (by norm_num [κ])) hc
        _ ≤ A * y₀ ^ (1 - κ) + c * y₀ ^ (1 - κ - 3 / 8) := by linarith
  refine ⟨hint, ?_, hsup⟩
  rw [hU, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hgA hgC]
  have e1 : ∫ y in Set.Ioc 0 y₀, y ^ (-κ) = y₀ ^ (1 - κ) / (1 - κ) := by
    rw [← intervalIntegral.integral_of_le hy₀.le, integral_rpow (Or.inl hκ1),
      show -κ + 1 = 1 - κ by ring, Real.zero_rpow (by norm_num [κ]), sub_zero]
  have e2 : ∫ y in Set.Ioi y₀, y ^ (-κ - 3 / 8) = y₀ ^ (1 - κ - 3 / 8) / (κ + 3 / 8 - 1) := by
    rw [integral_Ioi_rpow_of_lt hκ2 hy₀, show -κ - 3 / 8 + 1 = 1 - κ - 3 / 8 by ring, neg_div,
      ← div_neg]
    congr 1; ring
  have b1 : ∫ y in Set.Ioc 0 y₀, g y ≤ A * (y₀ ^ (1 - κ) / (1 - κ)) := by
    rw [← e1, ← integral_const_mul]
    exact setIntegral_mono_on hgA (iA.const_mul A) measurableSet_Ioc
      (fun y hy => (le_abs_self _).trans (g1 y hy))
  have b2 : ∫ y in Set.Ioi y₀, g y ≤ c * (y₀ ^ (1 - κ - 3 / 8) / (κ + 3 / 8 - 1)) := by
    rw [← e2, ← integral_const_mul]
    exact setIntegral_mono_on hgC (iC.const_mul c) measurableSet_Ioi
      (fun y hy => (le_abs_self _).trans (g2 y hy))
  linarith

/-- Lemma 5.1, (5.5): `‖L_x‖_* ≤ K Y^{-2} η^{3/2} (c₀ η)^{-1/125}` with `c₀ = 2π x^{1/4}/Y`. -/
theorem lstar_bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℕ in atTop, ∀ x : ℝ, 0 < x →
    0 < etaK Y x ∧ etaK Y x ≤ 1 ∧
    IntegrableOn (fun y => y ^ (-κ) * |Lx Y x y|) (Set.Ioi 0) ∧
    (∀ y : ℝ, 0 < y → y ^ (1 - κ) * |Lx Y x y| ≤
      K / (Y : ℝ) ^ 2 * etaK Y x ^ ((3 : ℝ) / 2) *
        (2 * π * x ^ ((1 : ℝ) / 4) / Y * etaK Y x) ^ (-(1 / 125 : ℝ))) ∧
    Lstar Y x ≤ K / (Y : ℝ) ^ 2 * etaK Y x ^ ((3 : ℝ) / 2) *
      (2 * π * x ^ ((1 : ℝ) / 4) / Y * etaK Y x) ^ (-(1 / 125 : ℝ)) := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hev⟩ := pointwise_bound
  refine ⟨501 * K₁ + 4 * K₂, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with Y hP hY1
  intro x hx
  obtain ⟨hη0, hη1, hP⟩ := hP x hx
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  set η := etaK Y x with hηdef
  set c₀ : ℝ := 2 * π * x ^ ((1 : ℝ) / 4) / Y with hc₀
  have hc₀pos : 0 < c₀ := by rw [hc₀]; positivity
  have hcη : 0 < c₀ * η := mul_pos hc₀pos hη0
  set y₀ : ℝ := (c₀ * η) ^ (-(4 : ℝ)) with hy₀
  have hy₀pos : 0 < y₀ := Real.rpow_pos_of_pos hcη _
  have hpsi : ∀ y : ℝ, 0 < y → psiY Y y x = c₀ * y ^ ((1 : ℝ) / 4) := by
    intro y hy
    rw [psiY, hc₀, Real.mul_rpow hx.le hy.le]; ring
  set A : ℝ := K₁ / (Y : ℝ) ^ 2 * η ^ ((3 : ℝ) / 2) with hA
  set c : ℝ := K₂ / (Y : ℝ) ^ 2 * c₀ ^ (-(3 / 2 : ℝ)) with hc
  have hA0 : 0 ≤ A := by rw [hA]; have := Real.rpow_nonneg hη0.le ((3 : ℝ) / 2); positivity
  have hc0 : 0 ≤ c := by rw [hc]; have := Real.rpow_nonneg hc₀pos.le (-(3 / 2 : ℝ)); positivity
  have h1 : ∀ y ∈ Set.Ioc 0 y₀, |Lx Y x y| ≤ A := by
    intro y hy
    refine (hP y hy.1).1 ?_
    rw [hpsi y hy.1]
    have h4 : y ^ ((1 : ℝ) / 4) ≤ y₀ ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow hy.1.le hy.2 (by norm_num)
    have h5 : y₀ ^ ((1 : ℝ) / 4) = (c₀ * η)⁻¹ := by
      rw [hy₀, ← Real.rpow_mul hcη.le, show -(4 : ℝ) * (1 / 4) = -1 by norm_num,
        Real.rpow_neg_one]
    calc c₀ * y ^ ((1 : ℝ) / 4) ≤ c₀ * (c₀ * η)⁻¹ :=
          mul_le_mul_of_nonneg_left (h5 ▸ h4) hc₀pos.le
      _ = 1 / η := by field_simp
  have h2 : ∀ y ∈ Set.Ioi y₀, |Lx Y x y| ≤ c * y ^ (-(3 / 8 : ℝ)) := by
    intro y hy
    have hy0 : 0 < y := lt_trans hy₀pos hy
    have := (hP y hy0).2
    rw [hpsi y hy0, Real.mul_rpow hc₀pos.le (Real.rpow_nonneg hy0.le _), ← Real.rpow_mul hy0.le,
      show (1 : ℝ) / 4 * (-(3 / 2)) = -(3 / 8) by norm_num] at this
    rw [hc]; linarith
  obtain ⟨hint, hI, hS⟩ := profile hy₀pos hA0 hc0
    ((Lx_continuous Y x).measurable) h1 h2
  -- the two terms of the bound in terms of `Q = η^{3/2} (c₀ η)^{-1/125}`
  set Q : ℝ := η ^ ((3 : ℝ) / 2) * (c₀ * η) ^ (-(1 / 125 : ℝ)) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (Real.rpow_nonneg hη0.le _) (Real.rpow_nonneg hcη.le _)
  have hy₀κ : y₀ ^ (1 - κ) = (c₀ * η) ^ (-(1 / 125 : ℝ)) := by
    rw [hy₀, ← Real.rpow_mul hcη.le]; norm_num [κ]
  have hy₀38 : y₀ ^ (1 - κ - 3 / 8) = (c₀ * η) ^ (-(1 / 125 : ℝ)) * (c₀ * η) ^ ((3 : ℝ) / 2) := by
    rw [show 1 - κ - 3 / 8 = (1 - κ) + (-(3 / 8 : ℝ)) by ring, Real.rpow_add hy₀pos, hy₀κ, hy₀,
      ← Real.rpow_mul hcη.le]
    norm_num
  have eA : A * y₀ ^ (1 - κ) = K₁ / (Y : ℝ) ^ 2 * Q := by rw [hA, hy₀κ, hQ]; ring
  have eC : c * y₀ ^ (1 - κ - 3 / 8) = K₂ / (Y : ℝ) ^ 2 * Q := by
    rw [hc, hy₀38, hQ, Real.mul_rpow (z := (3 : ℝ) / 2) hc₀pos.le hη0.le]
    have : c₀ ^ (-(3 / 2 : ℝ)) * c₀ ^ ((3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hc₀pos]; norm_num
    calc K₂ / (Y : ℝ) ^ 2 * c₀ ^ (-(3 / 2 : ℝ)) *
          ((c₀ * η) ^ (-(1 / 125 : ℝ)) * (c₀ ^ ((3 : ℝ) / 2) * η ^ ((3 : ℝ) / 2)))
        = K₂ / (Y : ℝ) ^ 2 * (c₀ ^ (-(3 / 2 : ℝ)) * c₀ ^ ((3 : ℝ) / 2)) *
            (η ^ ((3 : ℝ) / 2) * (c₀ * η) ^ (-(1 / 125 : ℝ))) := by ring
      _ = _ := by rw [this, mul_one]
  have hYQ1 : 0 ≤ K₁ / (Y : ℝ) ^ 2 * Q := by positivity
  have hYQ2 : 0 ≤ K₂ / (Y : ℝ) ^ 2 * Q := by positivity
  have hfinal : ∀ y : ℝ, 0 < y → y ^ (1 - κ) * |Lx Y x y| ≤ (501 * K₁ + 4 * K₂) / (Y : ℝ) ^ 2 * Q := by
    intro y hy
    have := hS y hy
    rw [eA, eC] at this
    have e : (501 * K₁ + 4 * K₂) / (Y : ℝ) ^ 2 * Q =
        K₁ / (Y : ℝ) ^ 2 * Q + K₂ / (Y : ℝ) ^ 2 * Q + 500 * (K₁ / (Y : ℝ) ^ 2 * Q) +
          3 * (K₂ / (Y : ℝ) ^ 2 * Q) := by ring
    linarith
  have hQeq : (501 * K₁ + 4 * K₂) / (Y : ℝ) ^ 2 * η ^ ((3 : ℝ) / 2) *
      (c₀ * η) ^ (-(1 / 125 : ℝ)) = (501 * K₁ + 4 * K₂) / (Y : ℝ) ^ 2 * Q := by rw [hQ]; ring
  refine ⟨hη0, hη1, hint, fun y hy => by rw [hQeq]; exact hfinal y hy, ?_⟩
  rw [hQeq]
  unfold Lstar
  have hsupB : (⨆ y : Set.Ioi (0 : ℝ), (y : ℝ) ^ (1 - κ) * |Lx Y x y|) ≤
      K₁ / (Y : ℝ) ^ 2 * Q + K₂ / (Y : ℝ) ^ 2 * Q := by
    have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩⟩
    apply ciSup_le
    intro y
    have := hS y.1 y.2
    rw [eA, eC] at this
    exact this
  have hIB : ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lx Y x y| ≤
      500 * (K₁ / (Y : ℝ) ^ 2 * Q) + 3 * (K₂ / (Y : ℝ) ^ 2 * Q) := by
    have hI' := hI
    have r1 : A * (y₀ ^ (1 - κ) / (1 - κ)) = 500 * (A * y₀ ^ (1 - κ)) := by
      norm_num [κ]; ring
    have r2 : c * (y₀ ^ (1 - κ - 3 / 8) / (κ + 3 / 8 - 1)) =
        1000 / 373 * (c * y₀ ^ (1 - κ - 3 / 8)) := by
      norm_num [κ]; ring
    rw [r1, r2, eA, eC] at hI'
    nlinarith
  have e : (501 * K₁ + 4 * K₂) / (Y : ℝ) ^ 2 * Q =
      K₁ / (Y : ℝ) ^ 2 * Q + K₂ / (Y : ℝ) ^ 2 * Q + 500 * (K₁ / (Y : ℝ) ^ 2 * Q) +
        3 * (K₂ / (Y : ℝ) ^ 2 * Q) := by ring
  linarith

end KernelAux
end SD4
