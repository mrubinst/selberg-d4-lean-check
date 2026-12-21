module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Interpolation at separated nodes -/

noncomputable section
open Real Finset
namespace Selberg

def lag {N : ℕ} (v : Fin N → ℝ) (x : ℝ) (i : Fin N) : ℝ :=
  ∏ j ∈ univ.erase i, (x-v j)/(v i-v j)

theorem lag_continuous {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    Continuous (fun x => lag v x i) := by
  unfold lag
  apply continuous_finsetProd
  exact fun j _ => (continuous_id.sub continuous_const).div_const _

theorem lag_bound {N : ℕ} {v : Fin N → ℝ} {x B : ℝ} (hB : 1 ≤ B)
    (h : ∀ i j, i ≠ j → |(x-v j)/(v i-v j)| ≤ B) (i : Fin N) :
    |lag v x i| ≤ B^N := by
  rw [lag, abs_prod]
  apply le_trans (b := ∏ _ ∈ univ.erase i, B)
  · exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j hj => h _ _ (mem_erase.mp hj).1.symm)
  rw [prod_const, card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ hB (Nat.sub_le ..)

open Polynomial in
theorem lag_moment {N : ℕ} {v : Fin N → ℝ} (h : Function.Injective v)
    (x : ℝ) {m : ℕ} (hm : m < N) :
    ∑ i, lag v x i * (v i-x)^m = (x-x)^m := by
  have hd : ((X - C x) ^ m).degree < ((univ : Finset (Fin N)).card : WithBot ℕ) := by
    rw [degree_pow, degree_X_sub_C, nsmul_one,card_univ,Fintype.card_fin]
    exact_mod_cast hm
  have he := congrArg (eval x) (Lagrange.eq_interpolate (v := v) (s := univ) h.injOn hd)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at he
  simp only [eval_pow,eval_sub,eval_X,eval_C,eval_mul,Lagrange.basis,eval_prod,
    Lagrange.basisDivisor] at he
  rw [he]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro j _
  exact div_eq_inv_mul _ _

/-- The Taylor polynomial evaluated using ordinary derivatives. -/
def polyApprox (f : ℝ → ℝ) (N : ℕ) (x y : ℝ) : ℝ :=
  ∑ m ∈ range N, ((m.factorial:ℝ)⁻¹ * (y-x)^m) * iteratedDeriv m f x

theorem lag_poly {N : ℕ} {v : Fin N → ℝ} (h : Function.Injective v)
    (x z : ℝ) (f : ℝ → ℝ) :
    ∑ i, lag v x i * polyApprox f N (z*x) (z*v i) = polyApprox f N (z*x) (z*x) := by
  simp only [polyApprox,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  calc
    _ = (m.factorial:ℝ)⁻¹ * z^m * (∑ i, lag v x i * (v i-x)^m) *
        iteratedDeriv m f (z*x) := by
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [← mul_sub,mul_pow]
      ring
    _ = _ := by rw [lag_moment h _ (mem_range.mp hm),← mul_sub,mul_pow]; ring

theorem approx_self {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (x : ℝ) :
    polyApprox f N x x = f x := by
  unfold polyApprox
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hN)]
  · simp
  · intro b _ hb
    simp [zero_pow hb]

theorem approx_error {N : ℕ} {f : ℝ → ℝ} (hN : 0 < N) (hf : ∀ m : ℕ, ContDiff ℝ m f)
    {x y : ℝ} (hxy : x < y) :
    ∃ u ∈ Set.Ioo x y, f y - polyApprox f N x y =
      iteratedDeriv N f u * (y-x)^N / (N.factorial:ℝ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨u,hu,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hxy.ne
    (by simpa using (hf (n+1)).contDiffOn (s := Set.uIcc x y))
  rw [Set.uIoo_of_lt hxy] at hu
  refine ⟨u,hu,?_⟩
  rw [← he, taylor_within_apply,polyApprox]
  congr 1
  refine sum_congr rfl ?_
  intro m _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy.ne)
    (hf m).contDiffAt Set.left_mem_uIcc, smul_eq_mul]

/-- A power coordinate on [x,4x]. -/
theorem power_increment {x a b r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : x ≤ a) (hab : a < b) (hb : b ≤ 4*x) :
    r/4 * (x^r/x) * (b-a) ≤ b^r-a^r ∧ b^r-a^r ≤ x^r/x * (b-a) := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (fun t => t^r) (fun t => r*t^(r-1)) hab
    (continuous_rpow_const hr.le).continuousOn (fun t ht =>
      hasDerivAt_rpow_const (.inl ((hx.trans_le ha).trans ht.1).ne'))
  have hxu := ha.trans hu.1.le
  have hu₀ := hx.trans_le hxu
  have hux := hu.2.le.trans hb
  change r*u^(r-1) = (b^r-a^r)/(b-a) at he
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he]
  constructor
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    rw [rpow_sub_one hu₀.ne',show r/4*(x^r/x) = r*(x^r/(4*x)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
      (rpow_le_rpow hx.le hxu hr.le) hu₀ hux) hr.le
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hab.le)
    rw [← rpow_sub_one hx.ne']
    exact (mul_le_of_le_one_left (by positivity) hr').trans
      (rpow_le_rpow_of_nonpos hx hxu (sub_nonpos.mpr hr'))

theorem lag_geometric {N : ℕ} {p : Fin N → ℝ} {x r H C : ℝ}
    (hx : 0 < x) (hr : 0 < r) (hr' : r ≤ 1) (hH : 0 < H) (hC : 1 ≤ C)
    (hp : ∀ i, x < p i ∧ p i ≤ 4*x ∧ p i-x ≤ C*H)
    (hsep : ∀ i j, i < j → H ≤ p j-p i) (i : Fin N) :
    |lag (fun j => p j ^ r) (x^r) i| ≤ (4*C/r)^N := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have h₁ : 1 ≤ 4*C/r := (one_le_div hr).mpr (by linarith)
  have h₂ (i j : Fin N) (hij : i < j) :
      r/4 * (x^r/x) * H ≤ p j^r-p i^r := by
    have h := hsep i j hij
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r/4*(x^r/x)))
    exact (power_increment hx hr hr' (hp i).1.le (by linarith) (hp j).2.1).1
  apply lag_bound h₁
  intro i j hij
  have h₃ : r/4 * (x^r/x) * H ≤ |p i^r-p j^r| := by
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]; exact (h₂ i j h).trans (le_abs_self _)
    · exact (h₂ j i h).trans (le_abs_self _)
  have h₄ := rpow_lt_rpow hx.le (hp j).1 hr
  rw [abs_div,abs_sub_comm,abs_of_pos (sub_pos.mpr h₄),
    div_le_iff₀ (lt_of_lt_of_le (by positivity) h₃)]
  calc
    _ ≤ x^r/x * (p j-x) := (power_increment hx hr hr' le_rfl (hp j).1 (hp j).2.1).2
    _ ≤ x^r/x * (C*H) := mul_le_mul_of_nonneg_left (hp j).2.2 (by positivity)
    _ = 4*C/r * (r/4 * (x^r/x) * H) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)

end Selberg
