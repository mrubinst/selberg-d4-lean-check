module

public import SelbergOrthogonality.Response
public import SelbergOrthogonality.Theta

@[expose] public section

/-! # The Gaussian eigenfunction identity for the mixed operator -/

noncomputable section
open Real Filter MeasureTheory Set Finset
namespace Selberg

def test (k q t x : ℝ) := gauss k q t x - t^(-k) * gauss k q t⁻¹ x

theorem gauss_continuous {k : ℝ} (hk : 0 < k) (q t : ℝ) : Continuous (gauss k q t) :=
  (continuous_const.mul (continuous_rpow_const (inv_nonneg.mpr hk.le))).rexp

theorem test_measurable {k : ℝ} (hk : 0 < k) (q t : ℝ) : Measurable (test k q t) :=
  ((gauss_continuous hk q t).sub ((gauss_continuous hk q t⁻¹).const_mul _)).measurable

theorem kernel_gauss {k q t : ℝ} (hk : 0 < k) (hq : 0 < q) (ht : 0 < t)
    (x : ℝ) : IntegrableOn (fun y => kernel k q x y * gauss k q t y) (Ioi 0) := by
  by_contra h
  have he := kernel_integral hk hq ht x
  rw [integral_undef h] at he
  exact (mul_pos (rpow_pos_of_pos ht _) (gauss_pos ..)).ne he

namespace Sampler
variable {d : Mode} {Y : ℝ} (A : Sampler d Y)

theorem D_off {x : ℝ} {p : ℕ} (hp : p ∉ primesTo (4*x)) : A.D x p = 0 := by
  by_contra h
  exact hp (mem_primesTo.mpr ⟨(A.loc h).2.1,(A.loc h).2.2.2.2.1⟩)

def sample (q x t : ℝ) := ∑ p ∈ primesTo (4*x), A.D x p * gauss d.k q t p

theorem K_gauss {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (x : ℝ) :
    IntegrableOn (fun y => A.K q x y * gauss d.k q t y) (Ioi 0) ∧
    (∫ y in Ioi 0, A.K q x y * gauss d.k q t y) =
      t^(-d.k) * (gauss d.k q t⁻¹ x - A.sample q x t⁻¹) := by
  let f (p : ℕ) (y : ℝ) := A.D x p * (kernel d.k q p y * gauss d.k q t y)
  have h (p : ℕ) (_ : p ∈ primesTo (4*x)) : IntegrableOn (f p) (Ioi 0) :=
    (kernel_gauss d.k_pos hq ht p).const_mul _
  have he : (fun y => A.K q x y * gauss d.k q t y) =
      fun y => kernel d.k q x y * gauss d.k q t y - ∑ p ∈ primesTo (4*x), f p y := by
    funext y
    rw [K,sub_mul,tsum_eq_sum (s := primesTo (4*x)) (fun p hp => by rw [A.D_off hp,zero_mul]),
      sum_mul]
    simp only [f,mul_assoc]
  rw [he]
  have hi := kernel_gauss d.k_pos hq ht x
  have hj := integrable_finsetSum _ h
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_finsetSum _ h,kernel_integral d.k_pos hq ht,
    mul_sub,sample,mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  unfold f
  rw [integral_const_mul,kernel_integral d.k_pos hq ht,mul_left_comm]

theorem L_gauss {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (x : ℝ) :
    Integrable (fun j => A.L q x j * gauss d.k q t (pt j)) mixed ∧
    (∫ j, A.L q x j * gauss d.k q t (pt j) ∂mixed) =
      - A.sample q x t + t^(-d.k) * (gauss d.k q t⁻¹ x - A.sample q x t⁻¹) := by
  obtain ⟨hi,h'⟩ := A.K_gauss hq ht x
  let f (j : Space) := A.L q x j * gauss d.k q t (pt j)
  have hm : Measurable (A.L q x) :=
    (A.L_measurable q).comp ((measurable_const (a := Sum.inr x)).prodMk measurable_id)
  have he : EqOn (fun y => A.K q x y * gauss d.k q t y) (fun y => f (.inr y)) (Ioi 0) :=
    fun y hy => by simp only [f,A.L_real q x (show 0 < y from hy),pt_real]
  have hz (p : ℕ) (hp : p ∉ primesTo (4*x)) : f (.inl p) = 0 := by
    simp [f,A.D_off hp]
  have hF : Integrable f mixed := mixed_integrable (f := f)
    (hm.mul ((gauss_continuous d.k_pos q t).measurable.comp pt_measurable))
    (summable_of_ne_finset_zero hz) (hi.congr_fun he measurableSet_Ioi)
  refine ⟨hF,?_⟩
  rw [mixed_integral hF,tsum_eq_sum hz, ← setIntegral_congr_fun measurableSet_Ioi he,h']
  simp [f,sample,sum_neg_distrib]

theorem L_test {q t : ℝ} (hq : 0 < q) (ht : 0 < t) (x : ℝ) :
    ∫ j, A.L q x j * test d.k q t (pt j) ∂mixed = -test d.k q t x := by
  obtain ⟨hi,hi'⟩ := A.L_gauss hq ht x
  obtain ⟨hj,hj'⟩ := A.L_gauss hq (inv_pos.mpr ht) x
  simp only [test,mul_sub, mul_left_comm (A.L q x _) (t^(-d.k))]
  rw [integral_sub hi (hj.const_mul _),integral_const_mul,hi',hj',inv_inv,inv_rpow ht.le]
  have ht' := rpow_pos_of_pos ht (-d.k)
  field_simp
  ring

end Sampler
theorem ordinary_le_one {n : ℕ} (hn : exp 1 ≤ (n:ℝ)) : ordinary n ≤ 1 := by
  have h := (le_log_iff_exp_le ((exp_pos 1).trans_le hn)).mpr hn
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

theorem allowance_gauss (d : Mode) (Y : ℝ) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    Integrable (fun u => d.allowance Y u * gauss d.k q t (pt u)) mixed := by
  refine mixed_integrable ((d.allowance_measurable Y).mul
    ((gauss_continuous d.k_pos q t).measurable.comp pt_measurable)) ?_ ?_
  · apply Summable.of_norm_bounded_eventually_nat
      ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 2)).mul_left
        (exp ((d.k*2)^2 / (q*t))))
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1))] with n hn
    have hn' : 0 < (n:ℝ) := (exp_pos 1).trans_le hn
    have hb := rpow_exp_bound (rpow_pos_of_pos hn' d.k⁻¹)
      (mul_nonneg d.k_pos.le (by norm_num : (0:ℝ) ≤ 2)) (mul_pos hq ht)
    rw [← rpow_mul hn'.le, inv_mul_cancel_left₀ d.k_pos.ne'] at hb
    have ha : d.allowance Y (.inl n) ≤ 1 := by
      simp only [Mode.allowance,Sum.elim_inl]
      split
      · exact (mul_le_of_le_one_left (rpow_nonneg hn'.le _) (ordinary_le_one hn)).trans
          (rpow_le_one_of_one_le_of_nonpos ((one_le_exp (by norm_num)).trans hn)
            (neg_nonpos.mpr d.σ_nonneg))
      · exact zero_le_one
    rw [norm_of_nonneg (mul_nonneg (d.allowance_nonneg Y _) (gauss_pos ..).le),pt_nat,
      ← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (gauss_pos ..).le ha) (by positivity)) (by rw [mul_comm]; exact hb)
  · apply (gauss_integrable d.k_pos hq ht (show -1 < -d.β by linarith [d.β_lt])).congr_fun
      _ measurableSet_Ioi
    intro x hx
    simp [Mode.allowance, show 0 < x from hx]

theorem allowance_test (d : Mode) (Y : ℝ) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    Integrable (fun u => d.allowance Y u * test d.k q t (pt u)) mixed := by
  simp only [test,mul_sub,mul_left_comm (d.allowance Y _) (t^(-d.k))]
  exact (allowance_gauss d Y hq ht).sub ((allowance_gauss d Y hq (inv_pos.mpr ht)).const_mul _)

def coefficients (v : ℕ → ℝ) : Coeff := extend (fun p => (v p : ℂ))

theorem coefficients_eq (v : ℕ → ℝ) (n : ℕ) : coefficients v n = ↑(extend v n) := by
  by_cases hn : Squarefree n
  · simp [coefficients,extend_eq _ hn,Complex.ofReal_prod]
  · simp [coefficients,extend_zero _ hn]

theorem theta_gauss {v : ℕ → ℝ} (hr : Ramanujan (coefficients v)) {k q t : ℝ}
    (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) :
    HasSum (fun n : ℕ => (↑(extend v n) : ℂ) * (gauss k q t n : ℂ))
      (theta (coefficients v) k q t) := by
  have he (n : ℕ) : exp (-freq k q n * t) = gauss k q t n := by
    unfold freq gauss
    ring_nf
  simpa only [he,coefficients_eq] using theta_hasSum hr hk hq ht

theorem Sampler.symmetry {d : Mode} {Y q : ℝ} (A : Sampler d Y) (hq : 0 < q)
    (hc : ∀ j, A.ColumnBound q j) {v : ℕ → ℝ} (hv : Prescription d v)
    {w : Space → ℝ} (hw : Within (d.allowance Y) w) (he : A.response q (seed Y v w) = w)
    (hr : Ramanujan (coefficients (localValue Y v w))) :
    ThetaSymmetry (theta (coefficients (localValue Y v w)) d.k q) d.k := by
  intro t ht
  have h₀ := Complex.hasSum_ofReal.mpr (A.test_identity hc hv hw he (test_measurable d.k_pos q t)
    (allowance_test d Y hq ht) (A.L_test hq ht))
  simp only [test, Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_sub,mul_sub,
    mul_left_comm _ (↑(t^(-d.k)) : ℂ)] at h₀
  have hh := sub_eq_zero.mp (((theta_gauss hr d.k_pos hq ht).sub
    ((theta_gauss hr d.k_pos hq (inv_pos.mpr ht)).mul_left (↑(t^(-d.k)) : ℂ))).unique h₀)
  rw [one_div,hh,← mul_assoc,← Complex.ofReal_mul,rpow_neg ht.le,
    mul_inv_cancel₀ (rpow_pos_of_pos ht d.k).ne',Complex.ofReal_one,one_mul]

end Selberg
