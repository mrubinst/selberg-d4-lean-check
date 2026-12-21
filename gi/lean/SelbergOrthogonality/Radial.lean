module

public import SelbergOrthogonality.Bessel
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # The Gaussian transform identity in the volume variable -/

noncomputable section
open MeasureTheory Real Filter Set
namespace Selberg

def gauss (k q t x : ℝ) := exp (-(q*t) * x ^ k⁻¹)

def kernel (k q x y : ℝ) := q ^ k / k * J k (q^2 * x ^ k⁻¹ * y ^ k⁻¹)

theorem gauss_pos (k q t x : ℝ) : 0 < gauss k q t x := exp_pos _

theorem gauss_le_one {q t x : ℝ} (k : ℝ) (hq : 0 < q) (ht : 0 < t) (hx : 0 ≤ x) :
    gauss k q t x ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (rpow_nonneg hx _))

theorem gauss_integrable {k q t s : ℝ} (hk : 0 < k) (hq : 0 < q) (ht : 0 < t)
    (hs : -1 < s) : IntegrableOn (fun x : ℝ => x^s * gauss k q t x) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_rpow hs (inv_pos.mpr hk) (mul_pos hq ht)

def jn (k a v : ℝ) (m : ℕ) (y : ℝ) :=
  jt k m (v * y ^ k⁻¹) * exp (-a * y ^ k⁻¹)

theorem jn_eq (k a v : ℝ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    jn k a v m y = jt k m v * (y ^ (k⁻¹ * (m:ℝ)) * exp (-a * y ^ k⁻¹)) := by
  rw [jn,jt,jt,rpow_mul_natCast hy.le, ← neg_mul, mul_pow]
  ring

theorem jn_integrable {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (v : ℝ) (m : ℕ) :
    IntegrableOn (jn k a v m) (Ioi 0) := by
  have hs : -1 < k⁻¹ * (m:ℝ) := lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity)
  apply ((integrableOn_rpow_mul_exp_neg_mul_rpow hs (inv_pos.mpr hk) ha).const_mul
    (jt k m v)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (jn_eq _ _ _ _ hy).symm

theorem jn_integral {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (v : ℝ) (m : ℕ) :
    ∫ y in Ioi 0, jn k a v m y =
      k * a ^ (-k) * ((-v/a)^m / (m.factorial:ℝ)) := by
  have hs : -1 < k⁻¹ * (m:ℝ) := lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity)
  have he : (k⁻¹ * (m:ℝ) + 1) / k⁻¹ = k + m := by field_simp; ring
  rw [integral_congr_ae (g := fun y => jt k m v *
    (y ^ (k⁻¹ * (m:ℝ)) * exp (-a * y ^ k⁻¹))) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact jn_eq _ _ _ _ hy)]
  rw [integral_const_mul,integral_rpow_mul_exp_neg_mul_rpow (inv_pos.mpr hk) hs ha,
    neg_div, he,neg_add, rpow_add ha, rpow_neg ha.le (m:ℝ), rpow_natCast,jt,div_pow]
  have hG := Gamma_pos_of_pos (show 0 < k+(m:ℝ) by positivity)
  field_simp

theorem jn_abs {k : ℝ} (hk : 0 < k) (a v : ℝ) (m : ℕ) {y : ℝ} (hy : 0 < y) :
    ‖jn k a v m y‖ = jn k a (-|v|) m y := by
  have hG := Gamma_pos_of_pos (show 0 < k+(m:ℝ) by positivity)
  rw [jn_eq _ _ _ _ hy,jn_eq _ _ _ _ hy,jt,jt,norm_mul,norm_div,norm_pow,
    norm_neg,Real.norm_eq_abs, neg_neg,norm_of_nonneg (by positivity), norm_of_nonneg (by positivity)]

theorem J_integral {k a : ℝ} (hk : 0 < k) (ha : 0 < a) (v : ℝ) :
    ∫ y : ℝ in Ioi 0, J k (v * y ^ k⁻¹) * exp (-a * y ^ k⁻¹) =
      k * a ^ (-k) * exp (-v/a) := by
  have hs : Summable fun m => ∫ y in Ioi 0, ‖jn k a v m y‖ := by
    apply ((summable_pow_div_factorial (-(-|v|)/a)).mul_left (k*a^(-k))).congr
    intro m
    rw [← jn_integral hk ha]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (jn_abs hk _ _ _ hy).symm
  have h := integral_tsum_of_summable_integral_norm (jn_integrable hk ha v) hs
  simp_rw [jn_integral hk ha,tsum_mul_left] at h
  have he (z : ℝ) : exp z = ∑' n : ℕ, z^n / (n.factorial:ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he (-v/a), h]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp [jn,J,tsum_mul_right]

theorem kernel_integral {k q t : ℝ} (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) (x : ℝ) :
    ∫ y in Ioi 0, kernel k q x y * gauss k q t y =
      t ^ (-k) * gauss k q t⁻¹ x := by
  simp only [kernel,gauss,mul_assoc (q^k/k)]
  rw [integral_const_mul, J_integral hk (mul_pos hq ht), mul_rpow hq.le ht.le,
    rpow_neg hq.le k,
    show -(q ^ 2 * x ^ k⁻¹) / (q*t) = -(q*t⁻¹) * x ^ k⁻¹ by field_simp]
  have := rpow_pos_of_pos hq k
  field_simp

end Selberg
