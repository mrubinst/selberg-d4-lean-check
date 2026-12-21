module

public import SelbergOrthogonality.MellinGrowth
public import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
public import Mathlib.Tactic.FunProp

@[expose] public section

/-! # Theta series with frequency q n^(1/k) -/

noncomputable section
open Set Real MeasureTheory Filter
open scoped ComplexConjugate Topology
namespace Selberg

def freq (k q : ℝ) (n : ℕ) : ℝ := q * (n : ℝ) ^ k⁻¹

def theta (a : Coeff) (k q t : ℝ) : ℂ :=
  ∑' n, a n * (↑(exp (-freq k q n * t)) : ℂ)

theorem Ramanujan.summable {a : Coeff} (ha : Ramanujan a) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable a s := by
  let x := (1 + s.re) / 2
  obtain ⟨C, hC⟩ := ha (x-1) (by unfold x; linarith)
  exact LSeriesSummable_of_le_const_mul_rpow (x := x) (by unfold x; linarith)
    ⟨C, fun n _ => hC n⟩

theorem Ramanujan.absSum {a : Coeff} (ha : Ramanujan a) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ s.re) := by
  have h : Summable (LSeries.term a s) := ha.summable hs
  refine h.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  by_cases h0 : n = 0 <;> simp [h0]

theorem freq_pos {q k : ℝ} (hq : 0 < q) {n : ℕ} (hn : n ≠ 0) : 0 < freq k q n := by
  unfold freq
  positivity

theorem freq_lower {q k : ℝ} (hk : 0 < k) (hq : 0 < q) {n : ℕ} (hn : n ≠ 0) :
    q ≤ freq k q n := by
  apply le_mul_of_one_le_right hq.le
  exact one_le_rpow (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn) (by positivity)

theorem theta_majorant {a : Coeff} (ha : Ramanujan a) {k q t : ℝ}
    (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) :
    Summable fun n : ℕ => ‖a n‖ * exp (-freq k q n * t) := by
  have h2 : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ)) := by
    simpa using ha.absSum (s := 2) (by norm_num)
  apply (h2.mul_right (exp ((k*2)^2 / (q*t)))).of_nonneg_of_le (fun n => by positivity)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < (n : ℝ) := by positivity
  have hb := rpow_exp_bound (rpow_pos_of_pos hn' k⁻¹) (show 0 ≤ k*2 by positivity)
    (mul_pos hq ht)
  rw [← rpow_mul hn'.le, inv_mul_cancel_left₀ hk.ne',
    show -(q*t) * (n : ℝ)^k⁻¹ = -freq k q n * t by unfold freq; ring] at hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hb (norm_nonneg (a n)))

theorem theta_hasSum {a : Coeff} (ha : Ramanujan a) {k q t : ℝ}
    (hk : 0 < k) (hq : 0 < q) (ht : 0 < t) :
    HasSum (fun n : ℕ => a n * (↑(exp (-freq k q n * t)) : ℂ)) (theta a k q t) := by
  apply Summable.hasSum
  exact (theta_majorant ha hk hq ht).of_norm_bounded fun n => by
    rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le]

theorem theta_continuous {a : Coeff} (ha : Ramanujan a) {k q : ℝ}
    (hk : 0 < k) (hq : 0 < q) : ContinuousOn (theta a k q) (Ioi 0) := by
  intro t ht
  have ht' := half_pos (mem_Ioi.mp ht)
  suffices ContinuousOn (theta a k q) (Ioi (t / 2)) from
    (this.continuousAt (Ioi_mem_nhds (half_lt_self (mem_Ioi.mp ht)))).continuousWithinAt
  refine continuousOn_tsum (f := fun (n : ℕ) (x : ℝ) =>
    a n * (↑(exp (-freq k q n * x)) : ℂ)) (fun _ => by fun_prop)
    (theta_majorant ha hk hq ht') ?_
  intro n x hx
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
  have hn : 0 ≤ freq k q n := by unfold freq; positivity
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (mem_Ioi.mp hx).le (neg_nonpos.mpr hn))) (norm_nonneg _)

theorem theta_decay {a : Coeff} (ha : Ramanujan a) {k q : ℝ}
    (hk : 0 < k) (hq : 0 < q) : ExpDecay (theta a k q) := by
  let u (n : ℕ) := ‖a n‖ * exp (-freq k q n * (1/2))
  have hu : Summable u := theta_majorant ha hk hq (by norm_num)
  refine ⟨q/2, ∑' n, u n, half_pos hq, tsum_nonneg (fun n => by unfold u; positivity),
    fun t ht => ?_⟩
  refine tsum_of_norm_bounded (hu.hasSum.mul_right _) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn, u]
  have hq' := freq_lower hk hq hn
  unfold u
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le, mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (norm_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq') (show 0 ≤ t by linarith)]

theorem theta_conj {a : Coeff} (ha : ∀ n, conj (a n) = a n) (k q t : ℝ) :
    conj (theta a k q t) = theta a k q t := by
  simp only [theta, Complex.conj_tsum, map_mul, Complex.conj_ofReal, ha]

theorem mellin_conj_real {f : ℝ → ℂ} (hf : ∀ t, conj (f t) = f t) (s : ℂ) :
    mellin f (conj s) = conj (mellin f s) := by
  unfold mellin
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h : (t : ℂ).arg ≠ π := by rw [Complex.arg_ofReal_of_nonneg (mem_Ioi.mp ht).le]; exact pi_pos.ne
  change (t : ℂ) ^ (conj s - 1) * f t = conj ((t : ℂ) ^ (s - 1) * f t)
  rw [map_mul, hf, show conj s - 1 = conj (s - 1) by simp,
    Complex.cpow_conj _ _ h, Complex.conj_ofReal]

/-- Analytic continuation and reflection of the Mellin transform. -/
theorem mellin_entire_reflect {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hf : ContinuousOn f (Ioi 0)) (hd : ExpDecay f) (hs : ThetaSymmetry f k) :
    Differentiable ℂ (mellin f) ∧ ∀ z : ℂ, mellin f (k-z) = mellin f z := by
  let P : WeakFEPair ℂ :=
    { f := f, g := f, k := k, ε := 1, f₀ := 0, g₀ := 0
      hf_int := hf.locallyIntegrableOn measurableSet_Ioi
      hg_int := hf.locallyIntegrableOn measurableSet_Ioi
      hk := hk, hε := one_ne_zero
      h_feq := fun x hx => by simpa using hs x hx
      hf_top := fun r => by simpa using hd.rapid r
      hg_top := fun r => by simpa using hd.rapid r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨by rw [← show P.f = f from rfl, ← hP.Λ_eq]; exact hP.differentiable_Λ,
    fun z => ?_⟩
  have he := P.functional_equation z
  rw [hP.Λ_eq, hP.symm_Λ_eq] at he
  change mellin f (k-z) = (1 : ℂ) • mellin f z at he
  rwa [one_smul] at he

end Selberg
