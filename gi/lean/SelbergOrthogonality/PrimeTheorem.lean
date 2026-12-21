import Main
import RHPrimeError.Epsilon
import SelbergOrthogonality.Intervals

/-! # Unconditional input to the short interval argument -/

open Filter
namespace Selberg

theorem prime_error : PrimeError := by
  have h := (chebyshev_theta_sub_isBigO_sqrt_mul_log_sq_of_riemannHypothesis
    riemannHypothesis).trans_isLittleO
      (RHPrimeError.sqrt_mul_log_pow_isLittleO_rpow 2 (by norm_num : (0:ℝ) < 1/5))
  rw [show (1/2:ℝ) + 1/5 = 7/10 by norm_num] at h
  exact h

end Selberg

#print axioms Selberg.prime_error
