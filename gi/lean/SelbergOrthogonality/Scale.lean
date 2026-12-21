module

public import SelbergOrthogonality.Strip

@[expose] public section

/-! # Finite order and the change of variables s = 1 + U z -/

noncomputable section
open Real
namespace Selberg

def scale (U : ℝ) (z : ℂ) := 1 + (U:ℂ) * z

theorem scale_line (U x t : ℝ) : scale U (line x t) = line (1+U*x) (U*t) := by
  unfold scale line
  push_cast
  ring

theorem scale_diff (U : ℝ) : Differentiable ℂ (scale U) := by unfold scale; fun_prop

theorem scale_bound (U : ℝ) (z : ℂ) : 1 + ‖scale U z‖ ≤ (2+|U|)*(1+‖z‖) := by
  have h := norm_add_le (1:ℂ) (U*z)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at h
  unfold scale
  linarith [abs_nonneg U,norm_nonneg z]

namespace FiniteOrder
variable {f g : ℂ → ℂ}

theorem mul (hf : FiniteOrder f) (hg : FiniteOrder g) :
    FiniteOrder (fun z => f z * g z) := by
  obtain ⟨C,hC,d,hd⟩ := hf
  obtain ⟨D,hD,e,he⟩ := hg
  refine ⟨C+D,by positivity,d+e,fun z => ?_⟩
  rw [norm_mul,add_mul,exp_add]
  have hz : 1 ≤ 1+‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  apply (mul_le_mul (hd z) (he z) (norm_nonneg _) (exp_pos _).le).trans
  gcongr <;> omega

theorem const (a : ℂ) : FiniteOrder (fun _ => a) := by
  refine ⟨‖a‖+1,by positivity,0,fun z => ?_⟩
  rw [pow_zero,mul_one]
  linarith [add_one_le_exp (‖a‖+1)]

theorem power (m : ℕ) : FiniteOrder (fun z : ℂ => z^m) := by
  refine ⟨(m:ℝ)+1,by positivity,1,fun z => ?_⟩
  rw [pow_one,norm_pow]
  have he : ‖z‖ ≤ exp ‖z‖ := by linarith [add_one_le_exp ‖z‖]
  apply (pow_le_pow_left₀ (norm_nonneg z) he m).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith [norm_nonneg z, Nat.cast_nonneg (α := ℝ) m]

theorem rescale (hf : FiniteOrder f) (U : ℝ) : FiniteOrder (fun z => f (scale U z)) := by
  obtain ⟨C,hC,d,hd⟩ := hf
  refine ⟨C*(2+|U|)^d,by positivity,d,fun z => ?_⟩
  apply (hd _).trans
  rw [mul_assoc,← mul_pow]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (scale_bound U z) _) hC.le)

theorem frequency {r : ℝ} (hr : 0 < r) (U : ℝ) :
    FiniteOrder (fun z => (r:ℂ) ^ (scale U z)) := by
  refine ⟨(|log r| + 1) * (2+|U|),by positivity,1,fun z => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr,rpow_def_of_pos hr,pow_one,exp_le_exp,
    mul_assoc]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    ((Complex.abs_re_le_norm _).trans ((le_add_of_nonneg_left zero_le_one).trans (scale_bound U z)))
    (abs_nonneg _) (by positivity)

end FiniteOrder

theorem frequency_diff {r : ℝ} (hr : 0 < r) (U : ℝ) :
    Differentiable ℂ (fun z => (r:ℂ) ^ (scale U z)) :=
  (scale_diff U).const_cpow (.inl (Complex.ofReal_ne_zero.mpr hr.ne'))

theorem frequency_norm {r : ℝ} (hr : 0 < r) (U x t : ℝ) :
    ‖(r:ℂ) ^ (scale U (line x t))‖ = r^(1+U*x) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr,scale_line,line_re]

end Selberg
