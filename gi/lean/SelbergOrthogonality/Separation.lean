module

public import SelbergOrthogonality.Cutoff

@[expose] public section

/-! # Exponential suppression of all frequencies away from n -/

noncomputable section
open Real MeasureTheory
namespace Selberg

def lineKernel (m : ℕ) (U r x t : ℝ) :=
  cutWeight m (line x t) * (r:ℂ)^(scale U (line x t))

def kernelMass (m : ℕ) (U r : ℝ) := ∫ t, lineKernel m U r U⁻¹ t

theorem kernelMass_shift (m : ℕ) {U r x : ℝ} (hU : 2 ≤ U) (hr : 0 < r) (hx : |x| ≤ 1) :
    kernelMass m U r = ∫ t, lineKernel m U r x t := by
  have h₀ : 0 < U := by linarith
  have hy : |U⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr h₀)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hh := strip_shift (f := fun z : ℂ => z^(2*m) * (r:ℂ)^scale U z)
    ((differentiable_pow _).mul (frequency_diff hr U))
    ((FiniteOrder.power _).mul (FiniteOrder.frequency hr U)) hy hx
  simpa only [kernelMass,lineKernel,cutWeight,mul_right_comm _ (damping _)] using hh

theorem lineKernel_integrable (m : ℕ) (U : ℝ) {r x : ℝ} (hr : 0 < r) (hx : |x| ≤ 1) :
    Integrable (lineKernel m U r x) := by
  have hh := strip_integrable (f := fun z : ℂ => z^(2*m) * (r:ℂ)^scale U z)
    ((differentiable_pow _).mul (frequency_diff hr U))
    ((FiniteOrder.power _).mul (FiniteOrder.frequency hr U)) hx
  unfold lineKernel cutWeight
  simp_rw [mul_right_comm _ (damping _)]
  exact hh

theorem kernelMass_one (m : ℕ) {U : ℝ} (hU : 2 ≤ U) : kernelMass m U 1 = mainMass m := by
  rw [kernelMass_shift m hU one_pos (show |(0:ℝ)| ≤ 1 by simp)]
  simp [mainMass,lineKernel]

theorem kernelMass_le (m : ℕ) {U r x : ℝ} (hU : 2 ≤ U) (hr : 0 < r) (hx : |x| ≤ 1) :
    ‖kernelMass m U r‖ ≤ (∫ t, moment m 0 t) * r^(1+U*x) := by
  rw [kernelMass_shift m hU hr hx, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((moment_integrable m 0).mul_const _)
  refine ae_of_all _ fun t => ?_
  rw [lineKernel,norm_mul,frequency_norm hr]
  exact mul_le_mul_of_nonneg_right (cutWeight_le_zero m hx t) (by positivity)

theorem ratio_log_sep {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hne : j ≠ n) :
    ∃ y : ℝ, |y| = 1/2 ∧ log ((n:ℝ)/j) * y ≤ -(1/(4*n)) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 0 < (n:ℝ)/j := by positivity
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨-(1/2),by norm_num,?_⟩
    have hs := one_sub_inv_le_log_of_pos hr
    rw [inv_div] at hs
    have hj' : (j:ℝ) + 1 ≤ n := by exact_mod_cast h
    have hh : (j:ℝ)/n + 1/n ≤ 1 := by
      rw [← add_div,div_le_iff₀ (by positivity),one_mul]
      exact hj'
    rw [show 1 / (4*(n:ℝ)) = (1/n)/4 by ring]
    linarith [show (0:ℝ) ≤ 1/n by positivity]
  · refine ⟨1/2,by norm_num,?_⟩
    have hj' : (n:ℝ)+1 ≤ j := by exact_mod_cast h
    have hu : (n:ℝ)/j ≤ n/(n+1:ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hj'
    have hv : (n:ℝ)/(n+1) + 1/(2*n) ≤ 1 := by
      field_simp
      linarith
    rw [show 1 / (4*(n:ℝ)) = (1/(2*n))/2 by ring]
    linarith [log_le_sub_one_of_pos hr]

theorem kernelMass_off (m : ℕ) {U : ℝ} (hU : 2 ≤ U) {n j : ℕ}
    (hn : 0 < n) (hj : 0 < j) (hne : j ≠ n) :
    ‖kernelMass m U ((n:ℝ)/j)‖ ≤
      (∫ t, moment m 0 t) * ((n:ℝ)/j)^2 * exp (-(U/(4*n))) := by
  obtain ⟨y,hy,hlog⟩ := ratio_log_sep hn hj hne
  have h₀ : 0 < U := by linarith
  have hi : U⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hU
  have hx : |U⁻¹ + y| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [hy, abs_of_pos (inv_pos.mpr h₀)]
    linarith
  have hr : 0 < (n:ℝ)/j := by positivity
  apply (kernelMass_le m hU hr hx).trans
  rw [show 1 + U * (U⁻¹ + y) = 2 + U*y by rw [mul_add,mul_inv_cancel₀ h₀.ne']; ring,
    rpow_add hr, rpow_two,rpow_def_of_pos hr,← mul_assoc]
  have hm : 0 ≤ ∫ t, moment m 0 t := integral_nonneg (moment_nonneg m 0)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hlog h₀.le).trans (le_of_eq (by ring))

end Selberg
