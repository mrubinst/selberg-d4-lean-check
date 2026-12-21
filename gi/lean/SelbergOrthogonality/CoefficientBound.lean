module

public import SelbergOrthogonality.Extraction

@[expose] public section

/-! # A coefficient bound from any polynomial estimate on a left vertical line -/

noncomputable section
open Real MeasureTheory
namespace Selberg

theorem transform_left {F : ℂ → ℂ} {C B U e x : ℝ} (hC : 0 < C) (hU : 2 ≤ U)
    (he : 0 ≤ e) (hx : |x| ≤ 1) (hxe : 1+U*x = -B)
    (hf : ∀ t : ℝ, ‖F (line (-B) t)‖ ≤ C * (1+|t|)^e)
    (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ‖transform F m U n x‖ ≤ C * (∫ t, moment m e t) * (n:ℝ)^(-B) * U^e := by
  have h₀ : 0 < U := by linarith
  have hn' : 0 < (n:ℝ) := by positivity
  have hh : ‖transform F m U n x‖ ≤
      ∫ t, C * (n:ℝ)^(-B) * U^e * moment m e t := by
    apply norm_integral_le_of_norm_le ((moment_integrable _ _).const_mul _)
    refine ae_of_all _ fun t => ?_
    dsimp only [lineKernel]
    rw [norm_mul,norm_mul,frequency_norm hn',scale_line,hxe]
    have ht : (1+|U*t|)^e ≤ U^e * (1+|t|)^e := by
      rw [← mul_rpow h₀.le (by positivity),abs_mul,abs_of_pos h₀]
      apply rpow_le_rpow (by positivity) _ he
      linarith
    calc
      _ ≤ C * (U^e * (1+|t|)^e) * (‖cutWeight m (line x t)‖ * (n:ℝ)^(-B)) :=
        mul_le_mul_of_nonneg_right ((hf _).trans
          (mul_le_mul_of_nonneg_left ht hC.le)) (by positivity)
      _ = C * (n:ℝ)^(-B) * U^e * (‖cutWeight m (line x t)‖ * (1+|t|)^e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (cutWeight_le m hx e t) (by positivity)
  rw [integral_const_mul] at hh
  exact hh.trans (le_of_eq (by ring))

theorem Continuation.coefficient_bound {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) {C B U e : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hU : 2 ≤ U) (hsize : 1+B ≤ U) (he : 0 ≤ e)
    (hf : ∀ t : ℝ, ‖value m g (line (-B) t)‖ ≤ C * (1+|t|)^e)
    {n : ℕ} (hn : 0 < n) :
    ‖a n‖ * ‖mainMass m‖ ≤ C * (∫ t, moment m e t) * (n:ℝ)^(-B) * U^e +
      offConstant a m * (n:ℝ)^2 * exp (-(U/(4*n))) := by
  have h₀ : 0 < U := by linarith
  let x := -((1+B)/U)
  have hx : |x| ≤ 1 := by
    rw [show x = _ from rfl,abs_neg,abs_of_pos (by positivity),div_le_iff₀ h₀,one_mul]
    exact hsize
  have hx' : x ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hxe : 1+U*x = -B := by unfold x; field_simp; ring
  have hl := transform_left hC hU he hx hxe hf m hn
  rw [← h.transform_shift hU hn hx hx'] at hl
  have hr := h.transform_error hU hn
  rw [← norm_mul]
  apply (le_trans _ (add_le_add hl hr))
  rw [norm_sub_rev]
  linarith [norm_sub_norm_le (a n * mainMass m) (transform (value m g) m U n U⁻¹)]

end Selberg
