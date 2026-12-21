module

public import SelbergOrthogonality.Reflection
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! # A contour shift for entire functions of arbitrary finite order

The factor exp(-cos z) has double exponential decay in |Re z| ≤ 1.
We center the original variable at its only possible pole before scaling.
-/

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace Selberg

def damping (z : ℂ) := Complex.exp (-Complex.cos z)

theorem damping_diff : Differentiable ℂ damping := by unfold damping; fun_prop

theorem line_norm_le {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) : ‖line x t‖ ≤ 1+|t| := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  exact add_le_add_left hx _

theorem damping_le {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) :
    ‖damping (line x t)‖ ≤ exp (-(cosh t/2)) := by
  have he : (Complex.cos (line x t)).re = cos x * cosh t := by
    rw [line,Complex.cos_add,Complex.cos_mul_I,Complex.sin_mul_I,
      ← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_cosh,← Complex.ofReal_sinh]
    simp only [Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]; ring
  have hc : 1/2 ≤ cos x := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs,one_pow] at h
    linarith [one_sub_sq_div_two_le_cos (x := x)]
  rw [damping,Complex.norm_exp,Complex.neg_re,he,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hc (cosh_pos t).le]

theorem exponent_bound {C : ℝ} (hC : 0 < C) (d : ℕ) :
    ∃ K : ℝ, ∀ t : ℝ, C * (2+|t|)^d - cosh t/2 ≤ K - t^2 := by
  have hs := ((isLittleO_pow_exp_atTop (n := d)).const_mul_left (C * 3^d)).def
    (by norm_num : (0:ℝ) < 1/8)
  have hs' := (isLittleO_pow_exp_atTop (n := 2)).def (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and (hs'.and (eventually_ge_atTop 1)))
  have hT' := (hT T le_rfl).2.2
  refine ⟨C * (2+T)^d + T^2, fun t => ?_⟩
  have hK : 0 ≤ C * (2+T)^d + T^2 := by
    have : 0 < T := by linarith
    positivity
  rw [← sq_abs t, ← cosh_abs]
  rcases le_total |t| T with h|h
  · have hh : C * (2+|t|)^d ≤ C * (2+T)^d := by gcongr
    have hj : |t|^2 ≤ T^2 := by gcongr
    linarith [cosh_pos |t|]
  obtain ⟨h₁,h₂,h₃⟩ := hT |t| h
  simp only [norm_of_nonneg (show 0 ≤ C * 3^d * |t|^d by positivity),
    norm_of_nonneg (exp_pos |t|).le] at h₁
  simp only [norm_of_nonneg (show 0 ≤ |t|^2 by positivity),
    norm_of_nonneg (exp_pos |t|).le] at h₂
  have he : C * (2+|t|)^d ≤ C * 3^d * |t|^d := by
    rw [mul_assoc,← mul_pow]
    gcongr
    linarith
  rw [cosh_eq]
  linarith [exp_pos (-|t|)]

theorem gaussian_strip {f : ℂ → ℂ} (h : FiniteOrder f) :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, |x| ≤ 1 → ∀ t : ℝ,
      ‖f (line x t) * damping (line x t)‖ ≤ D * exp (-1 * t^2) := by
  obtain ⟨C,hC,d,hd⟩ := h
  obtain ⟨K,hK⟩ := exponent_bound hC d
  refine ⟨exp K,exp_pos _,fun x hx t => ?_⟩
  rw [norm_mul]
  refine (mul_le_mul (hd _) (damping_le hx t) (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  have he : C * (1+‖line x t‖)^d ≤ C * (2+|t|)^d := by
    gcongr C * ?_ ^ d
    linarith [line_norm_le hx t]
  linarith [hK t]

theorem strip_integrable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ho : FiniteOrder f)
    {x : ℝ} (hx : |x| ≤ 1) :
    Integrable fun t : ℝ => f (line x t) * damping (line x t) := by
  obtain ⟨D,_,hd⟩ := gaussian_strip ho
  apply ((integrable_exp_neg_mul_sq zero_lt_one).const_mul D).mono' _ (ae_of_all _ (hd x hx))
  exact (show Continuous (fun t => f (line x t) * damping (line x t)) from
    (hf.continuous.mul damping_diff.continuous).comp (by unfold line; fun_prop :
      Continuous (line x))).aestronglyMeasurable

theorem horizontal_zero {f : ℂ → ℂ} (ho : FiniteOrder f)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    {r : ℝ → ℝ} (hr : Tendsto (fun T => r T ^ 2) atTop atTop) :
    Tendsto (fun T => ∫ u : ℝ in x..y, f (line u (r T)) * damping (line u (r T)))
      atTop (𝓝 0) := by
  obtain ⟨D,_,hd⟩ := gaussian_strip ho
  have he := ((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr)).const_mul D).mul_const
    |y-x|
  rw [mul_zero,zero_mul] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => norm_nonneg _) (fun T => ?_)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have hu' := uIcc_subset_Icc (abs_le.mp hx) (abs_le.mp hy) (uIoc_subset_uIcc hu)
  simpa using hd u (abs_le.mpr hu') (r T)

theorem strip_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (ho : FiniteOrder f)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (∫ t : ℝ, f (line x t) * damping (line x t)) =
      ∫ t : ℝ, f (line y t) * damping (line y t) := by
  have h₁ := horizontal_zero ho hx hy (r := fun T => -T) (by
    simpa only [neg_sq] using (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) :
      Tendsto (fun T : ℝ => T^2) atTop atTop))
  have h₂ := horizontal_zero ho hx hy (r := fun T => T) (tendsto_pow_atTop (by decide))
  have h₃ := intervalIntegral_tendsto_integral (strip_integrable hf ho hy)
    tendsto_neg_atTop_atBot tendsto_id
  have h₄ := intervalIntegral_tendsto_integral (strip_integrable hf ho hx)
    tendsto_neg_atTop_atBot tendsto_id
  have ht := (((h₁.sub h₂).add (h₃.const_mul Complex.I)).sub (h₄.const_mul Complex.I))
  have hz : (0:ℂ) - 0 + Complex.I * (∫ t, f (line y t) * damping (line y t)) -
      Complex.I * (∫ t, f (line x t) * damping (line x t)) = 0 := by
    apply tendsto_nhds_unique ht
    apply tendsto_const_nhds.congr'
    refine Eventually.of_forall fun T => ?_
    have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (fun z => f z * damping z) (line x (-T)) (line y T)
      ((hf.mul damping_diff).differentiableOn)
    simp only [line_re,line_im,smul_eq_mul] at hh
    exact hh.symm
  rw [sub_zero,zero_add,sub_eq_zero] at hz
  exact (mul_left_cancel₀ Complex.I_ne_zero hz).symm

end Selberg
