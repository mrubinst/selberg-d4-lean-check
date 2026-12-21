module

public import SelbergOrthogonality.Theta
public import SelbergOrthogonality.Squarefree

@[expose] public section

/-! # From the theta identity to a member of the Selberg class -/

noncomputable section
open Real Filter
open scoped ComplexConjugate
namespace Selberg

def arch {k q : ℝ} (hk : 0 < k) (hq : 0 < q) : Archimedean where
  Q := q ^ (-k)
  hQ := rpow_pos_of_pos hq _
  r := 1
  weight := fun _ => k
  shift := fun _ => 0
  hw := fun _ => hk
  hs := fun _ => le_rfl
  root := 1
  hr := norm_one

@[simp] theorem arch_degree {k q : ℝ} (hk : 0 < k) (hq : 0 < q) :
    (arch hk hq).degree = 2*k := by
  change 2 * (∑ _ : Fin 1, k) = 2*k
  simp

theorem arch_factor {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (s : ℂ) :
    (arch hk hq).factor s = (q : ℂ) ^ (-(k * s)) * Complex.Gamma (k * s) := by
  change (↑(q ^ (-k)) : ℂ) ^ s * (∏ _ : Fin 1, Complex.Gamma (k*s+0)) = _
  simp only [add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  rw [← Complex.cpow_mul_ofReal_nonneg hq.le, Complex.ofReal_neg, neg_mul]

def continuation (a : Coeff) (k q : ℝ) (s : ℂ) : ℂ :=
  mellin (theta a k q) (k*s) * (q : ℂ) ^ (k*s) * (Complex.Gamma (k*s))⁻¹

theorem continuation_zero (a : Coeff) (k q : ℝ) : continuation a k q 0 = 0 := by
  simp [continuation]

theorem completed_eq (a : Coeff) {k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    (s : ℂ) (hs : 0 < s.re) :
    (arch hk hq).factor s * continuation a k q s = mellin (theta a k q) (k*s) := by
  have hg : Complex.Gamma (k*s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.re_ofReal_mul]; positivity)
  have hq' : (q : ℂ) ^ (k*s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
  rw [arch_factor, continuation, Complex.cpow_neg]
  field_simp

theorem freq_rpow {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (n : ℕ) (r : ℝ) :
    freq k q n ^ (k*r) = q ^ (k*r) * (n:ℝ)^r := by
  rw [freq, mul_rpow hq.le (by positivity), ← rpow_mul (by positivity : 0 ≤ (n : ℝ)),
    inv_mul_cancel_left₀ hk.ne']

theorem freq_cpow {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (n : ℕ) (s : ℂ) :
    (freq k q n : ℂ) ^ (k*s) = (q : ℂ) ^ (k*s) * (n : ℂ)^s := by
  rw [freq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hq.le (by positivity),
    ← Complex.cpow_mul_ofReal_nonneg (by positivity : 0 ≤ (n : ℝ)),
    Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hk.ne'),
    Complex.ofReal_natCast]

theorem mellin_series {a : Coeff} (ha : Ramanujan a) {k q : ℝ}
    (hk : 0 < k) (hq : 0 < q) (s : ℂ) (hs : 0 < s.re)
    (hσ : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re)) :
    LSeriesHasSum a s (continuation a k q s) := by
  have hks : 0 < ((k : ℂ)*s).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos hk hs
  have hsum : Summable fun n : ℕ => ‖a n‖ / freq k q n ^ ((k : ℂ)*s).re := by
    simp_rw [Complex.re_ofReal_mul, freq_rpow hk hq, mul_comm (q ^ (k*s.re)), ← div_div]
    exact hσ.div_const _
  have H := hasSum_mellin (a := a) (p := freq k q) (F := theta a k q)
    (fun n => by
      by_cases hn : n = 0
      · exact .inl (by simp [hn])
      · exact .inr (freq_pos hq hn)) hks (fun _ ht => theta_hasSum ha hk hq ht) hsum
  refine ((H.mul_right ((q : ℂ)^(k*s))).mul_right ((Complex.Gamma (k*s))⁻¹)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [LSeries.term_of_ne_zero hn, freq_cpow hk hq]
  have hg := Complex.Gamma_ne_zero_of_re_pos hks
  have hq' : (q : ℂ) ^ (k*s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
    (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
  field_simp

theorem continuation_series {a : Coeff} (ha : Ramanujan a) {k q : ℝ}
    (hk : 0 < k) (hq : 0 < q) (s : ℂ) (hs : 1 < s.re) :
    LSeriesHasSum a s (continuation a k q s) :=
  mellin_series ha hk hq s (zero_lt_one.trans hs) (ha.absSum hs)

theorem theta_continuation {a : Coeff} (ha : Ramanujan a)
    (hreal : ∀ n, conj (a n) = a n) {k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    (h : ThetaSymmetry (theta a k q) k) :
    Continuation a (arch hk hq) 0 (continuation a k q) := by
  have hd := theta_decay ha hk hq
  obtain ⟨hdiff, hrefl⟩ := mellin_entire_reflect hk (theta_continuous ha hk hq) hd h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₁ : Differentiable ℂ (fun z : ℂ => (k:ℂ)*z) := by fun_prop
    exact ((hdiff.comp h₁).mul (h₁.const_cpow
      (.inl (Complex.ofReal_ne_zero.mpr hq.ne')))).mul
      (Complex.differentiable_one_div_Gamma.comp h₁)
  · have hu : QuadraticGrowth (fun z : ℂ => (q : ℂ) ^ (k*z)) := by
      simpa only [neg_mul, neg_neg] using (cpow_neg_growth hq).scale (-(k:ℂ))
    exact ((((mellin_growth hk h hd).scale k).mul hu).mul
      (reciprocal_gamma_growth.scale k)).finiteOrder
  · intro s hs
    rw [pow_zero, div_one]
    exact continuation_series ha hk hq s hs
  · intro s hs ht
    have hpos : 0 < (1 - conj s).re := by
      rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
      linarith
    rw [pow_zero, div_one, pow_zero, div_one, completed_eq a hk hq s hs,
      completed_eq a hk hq _ hpos, mul_sub, mul_one, hrefl]
    change _ = (1 : ℂ) * _
    rw [one_mul, show (k:ℂ)*conj s = conj (k*s) by simp, mellin_conj_real (theta_conj hreal k q),
      starRingEnd_self_apply]

theorem member_of_theta {v : ℕ → ℝ} {k q t : ℝ} (hk : 0 < k) (hq : 0 < q)
    (ht : t < 1/2) (hv : ∀ p : ℕ, p.Prime → |v p| ≤ (p : ℝ)^t)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → |v p| ≤ (p : ℝ)^ε)
    (h : ThetaSymmetry (theta (extend fun p => (v p : ℂ)) k q) k) :
    Member (extend fun p => (v p : ℂ)) := by
  have hg := ramanujan_extend (v := fun p => (v p : ℂ)) (by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hr)
  refine ⟨extend_mult _, hg, euler_extend ht (by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hv),
    arch hk hq, 0, _, theta_continuation hg ?_ hk hq h⟩
  intro n
  by_cases hn : Squarefree n
  · simp [extend_eq _ hn, map_prod]
  · simp [extend_zero _ hn]

end Selberg
