module

public import SelbergOrthogonality.Scale

@[expose] public section

/-! # The kernel for extracting an individual coefficient -/

noncomputable section
open Real MeasureTheory
namespace Selberg

def cutWeight (m : ℕ) (z : ℂ) := z^(2*m) * damping z

def moment (m : ℕ) (e t : ℝ) :=
  (1+|t|)^((2*m:ℕ) + e) * exp (-(cosh t/2))

theorem moment_nonneg (m : ℕ) (e t : ℝ) : 0 ≤ moment m e t := by unfold moment; positivity

theorem moment_integrable (m : ℕ) (e : ℝ) : Integrable (moment m e) := by
  let r : ℝ := (2*m:ℕ) + e
  obtain ⟨K,hK⟩ := exponent_bound (by positivity : 0 < |r|+1) 1
  apply ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (exp K)).mono'
  · apply Continuous.aestronglyMeasurable
    unfold moment
    simp_rw [show ∀ t : ℝ, (1+|t|)^((2*m:ℕ) + e) = exp (log (1+|t|) * ((2*m:ℕ) + e)) from
      fun _ => rpow_def_of_pos (by positivity) _]
    fun_prop (disch := intros; positivity)
  refine ae_of_all _ fun t => ?_
  rw [norm_of_nonneg (moment_nonneg m e t),moment,rpow_def_of_pos (by positivity : 0 < 1+|t|),
    ← exp_add,← exp_add,exp_le_exp]
  have hb : log (1+|t|) * r ≤ (|r|+1)*(2+|t|) := by
    rw [mul_comm]
    apply mul_le_mul (show r ≤ |r| + 1 by linarith [le_abs_self r])
    · linarith [log_le_self (by positivity : 0 ≤ 1+|t|)]
    · exact log_nonneg (by simp)
    · positivity
  have := hK t
  rw [pow_one] at this
  change log (1+|t|) * r + _ ≤ _
  linarith

theorem cutWeight_le (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) (e t : ℝ) :
    ‖cutWeight m (line x t)‖ * (1+|t|)^e ≤ moment m e t := by
  rw [cutWeight,norm_mul,norm_pow,moment,rpow_add (by positivity : 0 < 1 + |t|),
    rpow_natCast,mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (line_norm_le hx t) _) (by positivity))
    (damping_le hx t) (norm_nonneg _) (by positivity)

theorem cutWeight_le_zero (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) :
    ‖cutWeight m (line x t)‖ ≤ moment m 0 t := by simpa using cutWeight_le m hx 0 t

def mainMass (m : ℕ) := ∫ t : ℝ, cutWeight m (line 0 t)

theorem cutWeight_zero (m : ℕ) (t : ℝ) :
    cutWeight m (line 0 t) = (-1:ℂ)^m * ↑(t^(2*m) * exp (-cosh t)) := by
  simp only [cutWeight,line,Complex.ofReal_zero,zero_add,mul_pow,damping,Complex.cos_mul_I,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_cosh,Complex.ofReal_pow]
  rw [pow_mul Complex.I,Complex.I_sq]
  ring

theorem cutWeight_integrable (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    Integrable (fun t => cutWeight m (line x t)) :=
  strip_integrable (differentiable_pow _) (FiniteOrder.power _) hx

theorem mainMass_ne (m : ℕ) : mainMass m ≠ 0 := by
  let f (t : ℝ) := t^(2*m) * exp (-cosh t)
  have hc : Continuous f := by unfold f; fun_prop
  have hn (t : ℝ) : 0 ≤ f t := by unfold f; rw [pow_mul]; positivity
  have hi : Integrable f := by
    apply (cutWeight_integrable m (x := 0) (by simp)).norm.mono' hc.aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    simp only [cutWeight_zero,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Complex.norm_real,f]
    exact le_rfl
  have hp := integral_pos_of_integrable_nonneg_nonzero hc hi hn (x := 1)
    (by simp [f,(exp_pos _).ne'])
  unfold mainMass
  simp_rw [cutWeight_zero,integral_const_mul, integral_complex_ofReal]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.ofReal_ne_zero.mpr hp.ne')

end Selberg
