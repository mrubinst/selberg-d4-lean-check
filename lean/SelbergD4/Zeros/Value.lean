import SelbergD4.Zeros.Remainder

/-!
# The value of `F` at real `σ` and Proposition 10.2

`gY σ = Λ(σ) q^{2σ} / Γ(2σ)` with `Λ(σ) = ∫_0^∞ t^{2σ-1} Θ(t) dt` (9.5)–(9.6). With
`Θ(t) = H(t) + t^{-2} H(1/t)` and `H = hlow + R`, the low atoms integrate exactly and `R` is
controlled by `rE` (Remainder.lean); the reflected half is reduced to the first by `t ↦ 1/t`.
-/

noncomputable section
open Real MeasureTheory Set Filter Selberg
open scoped ENNReal

namespace SD4.Zeros

/-! ### Gu–Iskander's theta function and the value at real `σ` -/

theorem toCoeff_apply {a : ℕ → ℝ} (ha0 : a 0 = 0) (n : ℕ) : toCoeff a n = (a n : ℂ) := by
  by_cases hn : n = 0
  · subst hn; simp [toCoeff, ha0]
  · simp [toCoeff, hn]

theorem freq_eq (Y n : ℕ) : freq 2 (qY Y) n = qY Y * √(n : ℝ) := by
  unfold freq; rw [sqrt_eq_rpow]; norm_num

/-- Gu–Iskander's `theta (toCoeff a) 2 q` is our `Θ = thetaSum Y a`. -/
theorem theta_eq {Y : ℕ} {a : ℕ → ℝ} (ha0 : a 0 = 0) (t : ℝ) :
    Selberg.theta (toCoeff a) 2 (qY Y) t = (thetaSum Y a t : ℂ) := by
  unfold Selberg.theta thetaSum
  rw [Complex.ofReal_tsum]
  congr 1; funext n
  rw [toCoeff_apply ha0, freq_eq, Complex.ofReal_mul, Gt_eq]
  congr 3; ring

theorem thetaSum_continuousOn {Y : ℕ} (hY : 0 < Y) {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (hR : Ramanujan (toCoeff a)) : ContinuousOn (thetaSum Y a) (Ioi 0) := by
  have h := theta_continuous hR (by norm_num : (0 : ℝ) < 2) (qY_pos hY)
  have : thetaSum Y a = fun t => (theta (toCoeff a) 2 (qY Y) t).re := by
    funext t; rw [theta_eq ha0, Complex.ofReal_re]
  rw [this]
  exact Complex.continuous_re.comp_continuousOn h

/-- `Λ(σ) = ∫_0^∞ t^{2σ-1} Θ(t) dt`. -/
def Lam (Y : ℕ) (a : ℕ → ℝ) (σ : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (2 * σ - 1) * thetaSum Y a t

/-- (9.6) at real `σ`: `F(σ) = Λ(σ) q^{2σ} / Γ(2σ)`; in particular `F(σ)` is real. -/
theorem gY_real {Y : ℕ} (hY : 0 < Y) {a : ℕ → ℝ} (ha0 : a 0 = 0) (σ : ℝ) :
    gY Y a σ = ((Lam Y a σ * qY Y ^ (2 * σ) * (Gamma (2 * σ))⁻¹ : ℝ) : ℂ) := by
  have h2 : ((2 : ℝ) : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) := by push_cast; ring
  rw [gY, continuation, h2, Complex.ofReal_mul (Lam Y a σ * qY Y ^ (2 * σ)),
    Complex.ofReal_mul (Lam Y a σ), Complex.ofReal_inv, ← Complex.Gamma_ofReal,
    Complex.ofReal_cpow (qY_pos hY).le]
  congr 2
  rw [mellin, Lam, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  simp only [theta_eq ha0, smul_eq_mul]
  rw [Complex.ofReal_mul (t ^ (2 * σ - 1)), Complex.ofReal_cpow ht0.le]
  push_cast
  ring_nf

/-! ### The substitution `t ↦ 1/t` -/

theorem image_inv_Ioi : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact mem_Ioi.2 (inv_pos.2 (mem_Ioi.1 hx))
  · intro hy; exact ⟨y⁻¹, mem_Ioi.2 (inv_pos.2 (mem_Ioi.1 hy)), inv_inv y⟩

theorem lintegral_comp_inv (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g (1 / t) * ENNReal.ofReal (t ^ (-(2 : ℝ))) = ∫⁻ u in Ioi (0 : ℝ), g u := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun t : ℝ => t⁻¹) (f' := fun t => -(t ^ 2)⁻¹) measurableSet_Ioi
    (fun x hx => (hasDerivAt_inv (ne_of_gt hx)).hasDerivWithinAt) inv_injective.injOn g
  rw [image_inv_Ioi] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  simp only [one_div]
  rw [mul_comm, abs_neg, abs_of_pos (by positivity), rpow_neg ht0.le, rpow_two]

theorem integral_comp_inv (g : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), g (1 / t) * t ^ (-(2 : ℝ)) = ∫ u in Ioi (0 : ℝ), g u := by
  rw [← integral_comp_rpow_Ioi g (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  simp only [smul_eq_mul, one_div]
  rw [rpow_neg_one, show (-1 : ℝ) - 1 = -2 by norm_num]
  norm_num; ring

theorem integrableOn_comp_inv {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun t => g (1 / t) * t ^ (-(2 : ℝ))) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)).2 hg
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := ht
  simp only [smul_eq_mul, one_div]
  rw [rpow_neg_one, show (-1 : ℝ) - 1 = -2 by norm_num]
  norm_num; ring

/-! ### The atoms below `Y` -/

/-- `∑_{n<Y} z_n n^{-s}`. -/
def Ssum (Y : ℕ) (z : ℕ → ℝ) (s : ℝ) : ℝ := ∑ n ∈ Finset.range Y, z n * (n : ℝ) ^ (-s)

theorem hlow_mellin {Y : ℕ} (hY : 0 < Y) {z : ℕ → ℝ} (hz0 : z 0 = 0) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun t => hlow Y z t * t ^ (α - 1)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), hlow Y z t * t ^ (α - 1) = Gamma α * qY Y ^ (-α) * Ssum Y z (α / 2) := by
  have hq := qY_pos hY
  set F : ℕ → ℝ → ℝ := fun n t => if n = 0 then 0 else
    z n * (t ^ (α - 1) * exp (-((qY Y * √(n : ℝ)) * t))) with hF
  have heq : ∀ t, hlow Y z t * t ^ (α - 1) = ∑ n ∈ Finset.range Y, F n t := by
    intro t
    rw [hlow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hF]
    split_ifs with hn
    · subst hn; simp [hz0]
    · rw [Gt_eq, show -(qY Y * t) * √(n : ℝ) = -((qY Y * √(n : ℝ)) * t) by ring]; ring
  have hint : ∀ n, IntegrableOn (F n) (Ioi 0) := by
    intro n
    simp only [hF]
    split_ifs with hn
    · exact integrableOn_zero
    · have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact (gamma_integrableOn hα (mul_pos hq (sqrt_pos.2 hn0))).const_mul _
  have hval : ∀ n, ∫ t in Ioi (0 : ℝ), F n t = Gamma α * qY Y ^ (-α) * (z n * (n : ℝ) ^ (-(α / 2))) := by
    intro n
    simp only [hF]
    split_ifs with hn
    · subst hn; simp [hz0]
    · have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [integral_const_mul, gamma_integral hα (mul_pos hq (sqrt_pos.2 hn0)), lam_rpow hq hn0]
      rw [show -α / 2 = -(α / 2) by ring]; ring
  simp_rw [heq]
  refine ⟨integrable_finset_sum _ fun n _ => hint n, ?_⟩
  rw [integral_finset_sum _ fun n _ => hint n, Ssum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => hval n

/-! ### Proposition 10.2 at real `σ` -/

/-- `ε(α) = KG(α) (Y^{κ-α/2-0.98} ‖z‖ + Y^{κ-α/2} ∫ x^{-κ}|f|)`. -/
def epsR (Y : ℕ) (z : ℕ → ℝ) (f : ℝ → ℝ) (α : ℝ) : ℝ :=
  KG α * ((Y : ℝ) ^ (κ - α / 2 - 49 / 50) * wnorm z +
    (Y : ℝ) ^ (κ - α / 2) * ∫ x in Ioi 0, x ^ (-κ) * |f x|)

theorem epsR_nonneg {Y : ℕ} {z : ℕ → ℝ} {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α) :
    0 ≤ epsR Y z f α := by
  unfold epsR
  have hW : 0 ≤ wnorm z := tsum_nonneg fun n => mul_nonneg (abs_nonneg _)
    (rpow_nonneg (Nat.cast_nonneg _) _)
  have hD : 0 ≤ ∫ x in Ioi (0 : ℝ), x ^ (-κ) * |f x| :=
    setIntegral_nonneg measurableSet_Ioi fun x hx0 =>
      mul_nonneg (rpow_nonneg (le_of_lt hx0) _) (abs_nonneg _)
  have := KG_nonneg hα
  have : 0 ≤ (Y : ℝ) ^ (κ - α / 2 - 49 / 50) := rpow_nonneg (Nat.cast_nonneg _) _
  have : 0 ≤ (Y : ℝ) ^ (κ - α / 2) := rpow_nonneg (Nat.cast_nonneg _) _
  positivity

theorem lint_rE_le' {Y : ℕ} (hY : GoodY Y) {z : ℕ → ℝ} (hz : WSummable z) {f : ℝ → ℝ}
    (hf : DensOK f) {α : ℝ} (hα : AlphaOK α) :
    ∫⁻ t in Ioi 0, rE Y z f t * ENNReal.ofReal (t ^ (α - 1)) ≤
      ENNReal.ofReal (qY Y ^ (-α) * epsR Y z f α) := by
  refine (lint_rE_le hY hz hf hα).trans (le_of_eq ?_)
  unfold epsR; ring_nf

/-- Proposition 10.2 at real `σ`, with (10.7)'s main term kept exact:
`Λ(σ) = Γ(2σ) q^{-2σ} S(σ) + Γ(2-2σ) q^{-(2-2σ)} S(1-σ) + E`,
`|E| ≤ q^{-2σ} ε(2σ) + q^{-(2-2σ)} ε(2-2σ)`. -/
theorem Lam_approx {Y : ℕ} (hY : GoodY Y) {z : ℕ → ℝ} (hz : WSummable z) (hz0 : z 0 = 0)
    {f : ℝ → ℝ} (hf : DensOK f) {a : ℕ → ℝ} (hΘc : ContinuousOn (thetaSum Y a) (Ioi 0))
    (hΘ : ∀ t : ℝ, 0 < t →
      thetaSum Y a t = Hfun Y z f t + t ^ (-(2 : ℝ)) * Hfun Y z f (1 / t))
    {σ : ℝ} (h1 : AlphaOK (2 * σ)) (h2 : AlphaOK (2 - 2 * σ)) :
    |Lam Y a σ - (Gamma (2 * σ) * qY Y ^ (-(2 * σ)) * Ssum Y z σ +
        Gamma (2 - 2 * σ) * qY Y ^ (-(2 - 2 * σ)) * Ssum Y z (1 - σ))| ≤
      qY Y ^ (-(2 * σ)) * epsR Y z f (2 * σ) +
        qY Y ^ (-(2 - 2 * σ)) * epsR Y z f (2 - 2 * σ) := by
  have hY0 : 0 < Y := by have := hY.pos; omega
  have hq := hY.qpos
  -- the main term
  set m1 : ℝ → ℝ := fun t => hlow Y z t * t ^ (2 * σ - 1)
  set g2 : ℝ → ℝ := fun u => hlow Y z u * u ^ ((2 - 2 * σ) - 1)
  set m2 : ℝ → ℝ := fun t => g2 (1 / t) * t ^ (-(2 : ℝ))
  obtain ⟨hm1i', hm1v'⟩ := hlow_mellin hY0 hz0 h1.pos
  obtain ⟨hg2i, hg2v⟩ := hlow_mellin hY0 hz0 h2.pos
  have hm1i : IntegrableOn m1 (Ioi 0) := hm1i'
  have hm1v : ∫ t in Ioi (0 : ℝ), m1 t = Gamma (2 * σ) * qY Y ^ (-(2 * σ)) * Ssum Y z (2 * σ / 2) :=
    hm1v'
  have hm2i : IntegrableOn m2 (Ioi 0) := integrableOn_comp_inv hg2i
  have hm2v : ∫ t in Ioi (0 : ℝ), m2 t = Gamma (2 - 2 * σ) * qY Y ^ (-(2 - 2 * σ)) *
      Ssum Y z (1 - σ) := by
    rw [integral_comp_inv g2, hg2v, show (2 - 2 * σ) / 2 = 1 - σ by ring]
  rw [show 2 * σ / 2 = σ by ring] at hm1v
  -- the remainder `Ψ = t^{2σ-1} Θ - m1 - m2`
  set Ψ : ℝ → ℝ := fun t => t ^ (2 * σ - 1) * thetaSum Y a t - m1 t - m2 t with hΨ
  have hmeas1 : Measurable m1 := by
    simp only [m1, hlow, Gt]; fun_prop
  have hmeas2 : Measurable m2 := by
    simp only [m2, g2, hlow, Gt]; fun_prop
  have hΨm : AEStronglyMeasurable Ψ (volume.restrict (Ioi 0)) := by
    have hc : ContinuousOn (fun t : ℝ => t ^ (2 * σ - 1) * thetaSum Y a t) (Ioi 0) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul hΘc
    exact ((hc.aestronglyMeasurable measurableSet_Ioi).sub
      hmeas1.aestronglyMeasurable).sub hmeas2.aestronglyMeasurable
  -- pointwise bound
  set G : ℝ → ℝ≥0∞ := fun u => rE Y z f u * ENNReal.ofReal (u ^ ((2 - 2 * σ) - 1))
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ‖Ψ t‖ₑ ≤
      rE Y z f t * ENNReal.ofReal (t ^ (2 * σ - 1)) + G (1 / t) * ENNReal.ofReal (t ^ (-(2 : ℝ))) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hti : 0 < 1 / t := by positivity
    have hR1 := R_le hY hz f ht0
    have hR2 := R_le hY hz f hti
    set R1 := Hfun Y z f t - hlow Y z t
    set R2 := Hfun Y z f (1 / t) - hlow Y z (1 / t)
    have hw : (1 / t) ^ ((2 - 2 * σ) - 1) * t ^ (-(2 : ℝ)) = t ^ (-(2 : ℝ)) * t ^ (2 * σ - 1) := by
      rw [one_div, inv_rpow ht0.le, ← rpow_neg ht0.le]; ring_nf
    have hm2t : m2 t = hlow Y z (1 / t) * (t ^ (-(2 : ℝ)) * t ^ (2 * σ - 1)) := by
      rw [← hw, ← mul_assoc]
    have hΨt : Ψ t = R1 * t ^ (2 * σ - 1) + R2 * (t ^ (-(2 : ℝ)) * t ^ (2 * σ - 1)) := by
      simp only [hΨ]
      rw [hm2t, hΘ t ht0]
      simp only [m1, R1, R2]; ring
    have hA : 0 ≤ t ^ (2 * σ - 1) := rpow_nonneg ht0.le _
    have hB : 0 ≤ t ^ (-(2 : ℝ)) * t ^ (2 * σ - 1) := by positivity
    rw [enorm_eq_ofReal_abs, hΨt]
    calc ENNReal.ofReal |R1 * t ^ (2 * σ - 1) + R2 * (t ^ (-(2 : ℝ)) * t ^ (2 * σ - 1))|
        ≤ ENNReal.ofReal (|R1| * t ^ (2 * σ - 1) + |R2| * (t ^ (-(2 : ℝ)) * t ^ (2 * σ - 1))) := by
          apply ENNReal.ofReal_le_ofReal
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
      _ = ENNReal.ofReal |R1| * ENNReal.ofReal (t ^ (2 * σ - 1)) +
            ENNReal.ofReal |R2| * (ENNReal.ofReal ((1 / t) ^ ((2 - 2 * σ) - 1)) *
              ENNReal.ofReal (t ^ (-(2 : ℝ)))) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (abs_nonneg R1),
            ENNReal.ofReal_mul (abs_nonneg R2),
            ← ENNReal.ofReal_mul (rpow_nonneg (by positivity : (0:ℝ) ≤ 1 / t) _), hw]
      _ ≤ rE Y z f t * ENNReal.ofReal (t ^ (2 * σ - 1)) +
            G (1 / t) * ENNReal.ofReal (t ^ (-(2 : ℝ))) := by
          simp only [G, mul_assoc]
          gcongr
  have hGm : Measurable fun t : ℝ => G (1 / t) * ENNReal.ofReal (t ^ (-(2 : ℝ))) := by
    have hG : Measurable G := (rE_measurable Y z hf.1).mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    exact (hG.comp (measurable_const.div measurable_id)).mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hlint : ∫⁻ t in Ioi 0, ‖Ψ t‖ₑ ≤ ENNReal.ofReal (qY Y ^ (-(2 * σ)) * epsR Y z f (2 * σ) +
      qY Y ^ (-(2 - 2 * σ)) * epsR Y z f (2 - 2 * σ)) := by
    calc ∫⁻ t in Ioi 0, ‖Ψ t‖ₑ
        ≤ ∫⁻ t in Ioi 0, (rE Y z f t * ENNReal.ofReal (t ^ (2 * σ - 1)) +
            G (1 / t) * ENNReal.ofReal (t ^ (-(2 : ℝ)))) := setLIntegral_mono' measurableSet_Ioi hpt
      _ = (∫⁻ t in Ioi 0, rE Y z f t * ENNReal.ofReal (t ^ (2 * σ - 1))) +
            ∫⁻ t in Ioi 0, G t := by
          have hm : Measurable fun t : ℝ => rE Y z f t * ENNReal.ofReal (t ^ (2 * σ - 1)) :=
            (rE_measurable Y z hf.1).mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
          rw [lintegral_add_left hm, lintegral_comp_inv G]
      _ ≤ ENNReal.ofReal (qY Y ^ (-(2 * σ)) * epsR Y z f (2 * σ)) +
            ENNReal.ofReal (qY Y ^ (-(2 - 2 * σ)) * epsR Y z f (2 - 2 * σ)) :=
          add_le_add (lint_rE_le' hY hz hf h1) (lint_rE_le' hY hz hf h2)
      _ = _ := (ENNReal.ofReal_add (mul_nonneg (rpow_nonneg hq.le _) (epsR_nonneg h1.pos))
            (mul_nonneg (rpow_nonneg hq.le _) (epsR_nonneg h2.pos))).symm
  have hΨi : IntegrableOn Ψ (Ioi 0) :=
    ⟨hΨm, lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  have hsplit : Lam Y a σ = ∫ t in Ioi (0 : ℝ), (m1 t + m2 t + Ψ t) := by
    rw [Lam]; congr 1; funext t; simp only [hΨ]; ring
  have h12 : IntegrableOn (fun t => m1 t + m2 t) (Ioi 0) := hm1i.add hm2i
  rw [hsplit, integral_add h12 hΨi, integral_add hm1i hm2i, hm1v, hm2v]
  have hE : |∫ t in Ioi (0 : ℝ), Ψ t| ≤ qY Y ^ (-(2 * σ)) * epsR Y z f (2 * σ) +
      qY Y ^ (-(2 - 2 * σ)) * epsR Y z f (2 - 2 * σ) := by
    have h := (enorm_integral_le_lintegral_enorm Ψ (μ := volume.restrict (Ioi 0))).trans hlint
    rw [enorm_eq_ofReal_abs] at h
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (mul_nonneg (rpow_nonneg hq.le _) (epsR_nonneg h1.pos))
      (mul_nonneg (rpow_nonneg hq.le _) (epsR_nonneg h2.pos)))).1 h
  refine le_of_eq_of_le ?_ hE
  congr 1; ring

end SD4.Zeros
