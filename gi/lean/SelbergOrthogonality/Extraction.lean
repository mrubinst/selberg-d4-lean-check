module

public import SelbergOrthogonality.Separation
public import SelbergOrthogonality.DegreeGrowth

@[expose] public section

/-! # Extracting a coefficient on the line of absolute convergence -/

noncomputable section
open Real MeasureTheory
namespace Selberg

def transform (F : ℂ → ℂ) (m : ℕ) (U : ℝ) (n : ℕ) (x : ℝ) :=
  ∫ t : ℝ, F (scale U (line x t)) * lineKernel m U n x t

def secondMass (a : Coeff) := ∑' j : ℕ, ‖a j‖ / (j:ℝ)^2

def offConstant (a : Coeff) (m : ℕ) := secondMass a * (∫ t, moment m 0 t)

theorem second_sum {a : Coeff} {v : ℂ} (h : LSeriesHasSum a 2 v) :
    HasSum (fun j : ℕ => ‖a j‖ / (j:ℝ)^2) (secondMass a) := by
  have hs : Summable (LSeries.term a 2) := HasSum.summable h
  apply Summable.hasSum
  simpa only [norm_term,Complex.re_ofNat,rpow_two] using hs.norm

theorem inverse_unit {U : ℝ} (hU : 2 ≤ U) : |U⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < U))]
  exact inv_le_one_of_one_le₀ (by linarith)

theorem scale_inverse {U : ℝ} (hU : 2 ≤ U) (t : ℝ) :
    (scale U (line U⁻¹ t)).re = 2 := by
  rw [scale_line,line_re,mul_inv_cancel₀ (show U ≠ 0 by linarith)]
  norm_num

theorem kernel_term (a : Coeff) (m : ℕ) (U x t : ℝ) (j n : ℕ) :
    LSeries.term a (scale U (line x t)) j * lineKernel m U n x t =
      a j * lineKernel m U ((n:ℝ)/j) x t := by
  by_cases hj : j = 0
  · simp [hj]
  rw [LSeries.term_of_ne_zero hj,lineKernel,lineKernel,Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg j),
    Complex.ofReal_natCast]
  simp only [Complex.ofReal_natCast, div_eq_mul_inv]
  ring

namespace Continuation
variable {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g)

include h in
theorem transform_sum {U : ℝ} (hU : 2 ≤ U) {n : ℕ} (hn : 0 < n) :
    HasSum (fun j : ℕ => a j * kernelMass m U ((n:ℝ)/j))
      (transform (value m g) m U n U⁻¹) := by
  let K := lineKernel m U (n:ℝ) U⁻¹
  have hi : Integrable K := lineKernel_integrable _ _ (by positivity) (inverse_unit hU)
  let s := fun t => scale U (line U⁻¹ t)
  let f := fun j t => LSeries.term a (s t) j * K t
  have hf (j : ℕ) : Integrable (f j) := by
    by_cases hj : j = 0
    · simp [hj,f]
    simp_rw [show f j = fun t => a j * lineKernel m U ((n:ℝ)/j) U⁻¹ t from
      funext fun t => kernel_term a m U U⁻¹ t j n]
    exact (lineKernel_integrable _ _ (by positivity) (inverse_unit hU)).const_mul _
  have he (j : ℕ) (t : ℝ) : ‖f j t‖ = ‖a j‖ / (j:ℝ)^2 * ‖K t‖ := by
    rw [show f j t = LSeries.term a (scale U (line U⁻¹ t)) j * K t from rfl,norm_mul,
      norm_term,scale_inverse hU,rpow_two]
  have hs : Summable fun j => ∫ t, ‖f j t‖ := by
    simp_rw [he,integral_const_mul]
    exact (second_sum (h.series 2 (by norm_num))).summable.mul_right _
  have hp (t : ℝ) : (∑' j, f j t) = value m g (s t) * K t := by
    have hh : HasSum (LSeries.term a (s t)) (value m g (s t)) :=
      h.series _ (by rw [show s t = _ from rfl,scale_inverse hU]; norm_num)
    exact (hh.mul_right (K t)).tsum_eq
  have hr := hasSum_integral_of_summable_integral_norm hf hs
  simp_rw [hp] at hr
  apply hr.congr_fun
  intro j
  change a j * (∫ t, lineKernel m U ((n:ℝ)/j) U⁻¹ t) = ∫ t, f j t
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => (kernel_term a m U U⁻¹ t j n).symm)

include h in
theorem transform_error {U : ℝ} (hU : 2 ≤ U) {n : ℕ} (hn : 0 < n) :
    ‖transform (value m g) m U n U⁻¹ - a n * mainMass m‖ ≤
      offConstant a m * (n:ℝ)^2 * exp (-(U/(4*n))) := by
  let δ (j : ℕ) := if j = n then a n * mainMass m else 0
  have hd : HasSum δ (a n * mainMass m) := by
    simpa [δ] using hasSum_single (f := δ) n (fun j hj => by simp [δ,hj])
  have hs := h.transform_sum hU hn
  have ht := second_sum (h.series 2 (by norm_num))
  have hm : 0 ≤ ∫ t, moment m 0 t := integral_nonneg (moment_nonneg m 0)
  apply (hs.sub hd).norm_le_of_bounded (((ht.mul_right (∫ t, moment m 0 t)).mul_right
    ((n:ℝ)^2)).mul_right (exp (-(U/(4*n)))))
  intro j
  by_cases he : j = n
  · rw [he,show δ n = _ from ite_eq_left (rfl : n=n),
      div_self (by positivity : (n:ℝ) ≠ 0),kernelMass_one m hU,sub_self,norm_zero]
    positivity
  rw [show δ j = 0 from ite_eq_right he,sub_zero,norm_mul]
  by_cases hj : j = 0
  · simp [hj]
  apply (mul_le_mul_of_nonneg_left (kernelMass_off m hU hn (Nat.pos_of_ne_zero hj) he)
    (norm_nonneg (a j))).trans
  rw [div_pow]
  exact le_of_eq (by ring)

end Continuation
/-- Multiplication by the even power removes the possible pole at s = 1. -/
theorem Continuation.transform_shift {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) {U : ℝ} (hU : 2 ≤ U) {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : |x| ≤ 1) (hx' : x ≠ 0) :
    transform (value m g) m U n U⁻¹ = transform (value m g) m U n x := by
  let f := fun z : ℂ => g (scale U z) * ((U:ℂ)^m)⁻¹ * z^m * (↑(n:ℝ) : ℂ)^(scale U z)
  have h₀ : 0 < U := by linarith
  have hd : Differentiable ℂ f := (((h.entire.comp (scale_diff U)).mul
    (differentiable_const _)).mul (differentiable_pow m)).mul (frequency_diff (by positivity) _)
  have ho : FiniteOrder f := (((h.order.rescale U).mul
    (FiniteOrder.const _)).mul (FiniteOrder.power m)).mul (FiniteOrder.frequency (by positivity) _)
  have he (y : ℝ) (hy : y ≠ 0) :
      transform (value m g) m U n y = ∫ t : ℝ, f (line y t) * damping (line y t) := by
    apply integral_congr_ae
    refine ae_of_all _ fun t => ?_
    have hl : line y t ≠ 0 := fun h' => hy (by simpa using congrArg Complex.re h')
    have hu := Complex.ofReal_ne_zero.mpr h₀.ne'
    dsimp only [lineKernel,cutWeight,value,f]
    rw [show scale U (line y t) - 1 = (U:ℂ)*line y t by unfold scale; ring,
      mul_pow,show 2*m = m+m by omega,pow_add]
    field_simp
  rw [he U⁻¹ (by positivity),he x hx']
  exact strip_shift hd ho (inverse_unit hU) hx

end Selberg
