module

public import SelbergOrthogonality.CoefficientBound

@[expose] public section

/-! # Rapid decay of the coefficients in degree below one -/

noncomputable section
open Real Filter MeasureTheory Asymptotics
namespace Selberg

theorem scale_exponent {d : ℝ} (h : d < 1) :
    ∃ α : ℝ, 1 < α ∧ α*d < 1 := by
  refine ⟨1 + (1-d)/2,by linarith,?_⟩
  nlinarith [sq_nonneg d]

theorem decay_scale {α : ℝ} (hα : 1 < α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x →
      x^2 * exp (-(x^α/(4*x))) ≤ K * x^(-R) := by
  let c := (2+R)/(α-1)
  have h₁ : 0 < α-1 := by linarith
  have hc : 0 ≤ c := div_nonneg (by positivity) h₁.le
  refine ⟨_,exp_pos (c^2/(1/4)),fun x hx => ?_⟩
  have hb := rpow_exp_bound (rpow_pos_of_pos hx (α-1)) hc
    (show (0:ℝ) < 1/4 by norm_num)
  rw [← rpow_mul hx.le,show (α-1)*c = 2+R by unfold c; field_simp,rpow_add hx,rpow_two,
    rpow_sub_one hx.ne',show -(1/4)*(x^α/x) = -(x^α/(4*x)) by ring] at hb
  rw [rpow_neg hx.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_right_comm]
  exact hb

theorem offConstant_nonneg (a : Coeff) (m : ℕ) : 0 ≤ offConstant a m :=
  mul_nonneg (tsum_nonneg fun _ => by positivity)
    (integral_nonneg (moment_nonneg m 0))

theorem small_degree_line {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) (ha : a 1 = 1) {α : ℝ} (hd : α*A.degree < 1)
    (R : ℝ) :
    ∃ B e : ℝ, 0 < B ∧ 0 ≤ e ∧ -B + α * e ≤ -R ∧
      Upper (fun t => value m g (line (-B) t)) e := by
  obtain ⟨E,hE⟩ := h.growth ha
  have ht := (tendsto_id.const_mul_atTop (sub_pos.mpr hd)).eventually
    (eventually_ge_atTop (R + α * (A.degree/2 + |E|)))
  obtain ⟨B,hB,hB',hB''⟩ := (hE.and (ht.and (eventually_gt_atTop 0))).exists
  have := A.degree_nonneg
  refine ⟨B,A.degree * (B+1/2) + |E|,hB'',by positivity,?_,
    hB.1.mono (by linarith [le_abs_self E])⟩
  change R + α * (A.degree/2 + |E|) ≤ (1-α*A.degree)*B at hB'
  linarith

theorem Continuation.rapid {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) (ha : a 1 = 1) (hd : A.degree < 1) {R : ℝ}
    (hR : 0 ≤ R) : (fun n : ℕ => a n) =O[atTop] fun n : ℕ => (n:ℝ)^(-R) := by
  obtain ⟨α,hα,hα'⟩ := scale_exponent hd
  obtain ⟨K,_,hK⟩ := decay_scale hα hR
  obtain ⟨B,e,hB,he,hbe,C,hC,hf⟩ := small_degree_line h ha hα' R
  have hm : 0 ≤ ∫ t, moment m e t := integral_nonneg (moment_nonneg m e)
  let D := C * (∫ t, moment m e t)
  have hD : 0 ≤ D := mul_nonneg hC.le hm
  have hu := (tendsto_rpow_atTop (zero_lt_one.trans hα)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply IsBigO.of_bound ((D + offConstant a m * K) / ‖mainMass m‖)
  filter_upwards [hu.eventually (eventually_ge_atTop 2),
    hu.eventually (eventually_ge_atTop (1+B)), eventually_gt_atTop 0] with n hU hsize hn
  have hn' : 0 < (n:ℝ) := by positivity
  have ht := h.coefficient_bound (U := (n:ℝ)^α) hC hB hU hsize he hf hn
  rw [norm_of_nonneg (rpow_pos_of_pos hn' _).le,div_mul_eq_mul_div,
    le_div_iff₀ (norm_pos_iff.mpr (mainMass_ne m)),add_mul]
  apply ht.trans
  apply add_le_add
  · rw [mul_assoc,← rpow_mul hn'.le,← rpow_add hn']
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) hbe) hD
  · rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK _ hn') (offConstant_nonneg _ _)

theorem Continuation.everywhere {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) (ha : a 1 = 1) (hd : A.degree < 1) (s : ℂ) :
    LSeriesSummable a s := by
  apply LSeriesSummable_of_isBigO_rpow (x := 1 - (2+|s.re|)) (by linarith [neg_le_abs s.re])
  rw [show 1 - (2+|s.re|)-1 = -(2+|s.re|) by ring]
  exact h.rapid ha hd (by positivity)

end Selberg
