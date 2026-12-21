module

public import SelbergOrthogonality.LocalFactors
public import SelbergOrthogonality.PrimePowers
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

/-! # Taylor coefficients of the exponential of a local logarithm -/

noncomputable section
open Real Filter Metric
namespace Selberg

def logFactor (b : ℕ → ℂ) (z : ℂ) := Complex.exp (localLog b z)

def logCoeff (b : ℕ → ℂ) (j : ℕ) :=
  (j.factorial:ℂ)⁻¹ * iteratedDeriv j (logFactor b) 0

@[simp] theorem localLog_zero (b : ℕ → ℂ) : localLog b 0 = 0 := by
  simp [localLog]

@[simp] theorem logCoeff_zero (b : ℕ → ℂ) : logCoeff b 0 = 1 := by
  simp [logCoeff,logFactor]

structure LogBound (p : ℕ) (θ C : ℝ) (b : ℕ → ℂ) : Prop where
  prime : p.Prime
  exponent : θ < 1/2
  positive : 0 < C
  bound : ∀ j : ℕ, 0 < j → ‖b j‖ ≤ C * (p:ℝ)^((j:ℝ)*θ)

namespace LogBound
variable {p : ℕ} {θ C : ℝ} {b : ℕ → ℂ} (h : LogBound p θ C b)
include h

theorem term_le (j : ℕ) (z : ℂ) :
    ‖b (j+1) * z^(j+1)‖ ≤ C * ((p:ℝ)^θ * ‖z‖)^(j+1) := by
  have hb := h.bound _ (Nat.succ_pos j)
  rw [mul_comm (↑(j+1:ℕ):ℝ),rpow_mul (Nat.cast_nonneg _),rpow_natCast] at hb
  rw [norm_mul,norm_pow,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem minor (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ (p:ℝ)^(-(2:ℝ))) :
    ‖b (j+1) * z^(j+1)‖ ≤ C * (1/2)^j := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast h.prime.two_le
  have hp' : 0 < (p:ℝ) := by linarith
  apply (h.term_le j z).trans
  have hm : (p:ℝ)^θ * ‖z‖ ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left hz (rpow_pos_of_pos hp' _).le).trans
    rw [← rpow_add hp']
    apply (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (p:ℝ))
      (by linarith [h.exponent] : θ + -2 ≤ -1)).trans
    rw [rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) hp
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by positivity) hm _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ)) h.positive.le

theorem on_disk : DifferentiableOn ℂ (localLog b) (ball 0 ((p:ℝ)^(-(1/2:ℝ)))) := by
  obtain ⟨_,_,hr,hd,_⟩ := log_radius h.prime h.exponent h.positive h.bound
  exact hd.mono (ball_subset_ball hr.le)

theorem series {z : ℂ} (hz : ‖z‖ < (p:ℝ)⁻¹) :
    HasSum (fun j => logCoeff b j * z^j) (logFactor b z) := by
  have hp : 1 < (p:ℝ) := Nat.one_lt_cast.mpr h.prime.one_lt
  have hi : (p:ℝ)⁻¹ < (p:ℝ)^(-(1/2:ℝ)) := by
    rw [← rpow_neg_one]
    exact rpow_lt_rpow_of_exponent_lt hp (by norm_num)
  apply (Complex.hasSum_taylorSeries_on_ball h.on_disk.cexp
    (mem_ball_zero_iff.mpr (hz.trans hi))).congr_fun
  intro j
  simp only [logCoeff,sub_zero,smul_eq_mul]
  rw [mul_right_comm,mul_assoc]
  rfl

theorem first : logCoeff b 1 = b 1 := by
  let f := fun (j : ℕ) (z : ℂ) => b (j+1) * z^(j+1)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr h.prime.pos
  have hs := (summable_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left C
  have hd := Complex.hasSum_deriv_of_summable_norm (F := f) hs (fun j => by unfold f; fun_prop)
    isOpen_ball (fun j z hz => h.minor j z (mem_ball_zero_iff.mp hz).le)
    (mem_ball_self (rpow_pos_of_pos hp _))
  have hder (j : ℕ) : deriv (f j) 0 = b (j+1) * (↑(j+1:ℕ) * (0:ℂ)^j) := by
    unfold f
    rw [deriv_const_mul _ (by fun_prop),deriv_pow_field,Nat.add_sub_cancel]
  have he : deriv (localLog b) 0 = b 1 := by
    have ht := hd.unique (hasSum_single 0 (fun j hj => by simp [hder,zero_pow hj]))
    simpa [hder] using! ht
  have hu := (h.on_disk.differentiableAt (isOpen_ball.mem_nhds
    (mem_ball_self (rpow_pos_of_pos hp _)))).hasDerivAt.cexp
  have hv : deriv (logFactor b) 0 = Complex.exp (localLog b 0) * deriv (localLog b) 0 := hu.deriv
  simp [logCoeff,hv,he]

theorem coefficient (j : ℕ) : ‖logCoeff b j‖ ≤ exp (2*C) * ((p:ℝ)^2)^j := by
  have hp : 1 < (p:ℝ) := Nat.one_lt_cast.mpr h.prime.one_lt
  have hp₀ : 0 < (p:ℝ) := zero_lt_one.trans hp
  have hs : HasSum (fun i : ℕ => C * ((1:ℝ)/2)^i) (2*C) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left C using 1
    ring
  have hr := rpow_lt_rpow_of_exponent_lt hp (by norm_num : -(2:ℝ) < -(1/2))
  have hu : DiffContOnCl ℂ (logFactor b) (ball 0 ((p:ℝ)^(-(2:ℝ)))) :=
    h.on_disk.cexp.diffContOnCl_ball (closedBall_subset_ball hr)
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (rpow_pos_of_pos hp₀ _) hu (C := exp (2*C)) (by
      intro z hz
      rw [logFactor,Complex.norm_exp,exp_le_exp]
      apply (Complex.re_le_norm _).trans
      exact tsum_of_norm_bounded hs (fun i => h.minor i z (mem_closedBall_zero_iff.mp
        (sphere_subset_closedBall hz))))
  rw [rpow_neg hp₀.le,rpow_two,inv_pow,div_inv_eq_mul] at ht
  rw [logCoeff,norm_mul,norm_inv,Complex.norm_natCast]
  have hj : (0:ℝ) < j.factorial := by positivity
  rwa [inv_mul_le_iff₀ hj,← mul_assoc]

end LogBound
end Selberg
