module

public import SelbergOrthogonality.Definitions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Global growth estimates for the completion factors -/

noncomputable section
open Filter Finset Real
open scoped Topology
namespace Selberg

def QuadraticGrowth (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖g z‖ ≤ exp (C * (1 + ‖z‖)^2)

theorem QuadraticGrowth.finiteOrder {g : ℂ → ℂ} (hg : QuadraticGrowth g) :
    FiniteOrder g := by
  obtain ⟨C, hc, h⟩ := hg
  exact ⟨C, hc, 2, h⟩

theorem QuadraticGrowth.mul {g h : ℂ → ℂ} (hg : QuadraticGrowth g) (hh : QuadraticGrowth h) :
    QuadraticGrowth (fun z => g z * h z) := by
  obtain ⟨C, hc, h₁⟩ := hg
  obtain ⟨D, hd, h₂⟩ := hh
  refine ⟨C+D, by positivity, fun z => ?_⟩
  rw [norm_mul, add_mul, exp_add]
  exact mul_le_mul (h₁ z) (h₂ z) (norm_nonneg _) (exp_pos _).le

theorem QuadraticGrowth.scale {g : ℂ → ℂ} (hg : QuadraticGrowth g) (a : ℂ) :
    QuadraticGrowth (fun z => g (a*z)) := by
  obtain ⟨C, hc, h⟩ := hg
  refine ⟨C * (1 + ‖a‖)^2, by positivity, fun z => (h _).trans ?_⟩
  rw [norm_mul, mul_assoc, ← mul_pow]
  gcongr
  nlinarith [norm_nonneg a, norm_nonneg z]

theorem cpow_neg_growth {q : ℝ} (hq : 0 < q) :
    QuadraticGrowth (fun z : ℂ => (q : ℂ) ^ (-z)) := by
  refine ⟨1 + |log q|, by positivity, fun z => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, rpow_def_of_pos hq, exp_le_exp]
  calc
    _ ≤ |log q * (-z).re| := le_abs_self _
    _ ≤ |log q| * ‖z‖ := by
      rw [abs_mul, Complex.neg_re, abs_neg]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    _ ≤ _ := mul_le_mul (by linarith) (by nlinarith [norm_nonneg z]) (by positivity)
      (by positivity)

private theorem gamma_factor_bound (z : ℂ) (i : ℕ) :
    ‖1 + z / ((i+1 : ℕ) : ℂ)‖ ≤
      exp (z.re * ((i+1 : ℕ) : ℝ)⁻¹ + ‖z‖^2 / 2 * (((i+1 : ℕ) : ℝ)^2)⁻¹) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq (exp _), ← exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  rw [← Complex.normSq_eq_norm_sq, add_comm (1 : ℂ), Complex.normSq_add,
    Complex.normSq_one, Complex.normSq_div, Complex.normSq_natCast, map_one, mul_one,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.normSq_eq_norm_sq]
  exact le_of_eq (by ring)

private theorem gamma_limit_prod (z : ℂ) (n : ℕ) :
    (Complex.GammaSeq z n)⁻¹ =
      z * (∏ i ∈ range n, (1 + z / ((i+1 : ℕ) : ℂ))) / (n : ℂ)^z := by
  rw [Complex.GammaSeq, inv_div, prod_range_succ', Nat.cast_zero, add_zero,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  have h (i : ℕ) : 1 + z / ((i+1 : ℕ) : ℂ) =
      (z + ((i+1 : ℕ) : ℂ)) / ((i+1 : ℕ) : ℂ) := by
    rw [add_div, div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), add_comm]
  simp_rw [h, prod_div_distrib]
  rw [mul_div_assoc', div_div]
  ring

private def reciprocalSum : ℝ := ∑' i : ℕ, (((i+1 : ℕ) : ℝ)^2)⁻¹

private theorem reciprocalSum_nonneg : 0 ≤ reciprocalSum :=
  tsum_nonneg fun _ => by positivity

private theorem gamma_limit_estimate (z : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖(Complex.GammaSeq z n)⁻¹‖ ≤
      exp (‖z‖ + ‖z‖ + ‖z‖^2 / 2 * reciprocalSum) := by
  have hsum : ∑ i ∈ range n, (((i+1 : ℕ) : ℝ)^2)⁻¹ ≤ reciprocalSum :=
    ((summable_nat_add_iff 1).mpr (summable_nat_pow_inv.mpr (by decide : 1 < 2))).sum_le_tsum
      _ fun _ _ => by positivity
  have hu : (∑ i ∈ range n, ((i+1 : ℕ) : ℝ)⁻¹) = (harmonic n : ℝ) := by
    simp [harmonic]
  have hlo : log n ≤ (harmonic n : ℝ) := by
    simpa using log_le_harmonic_floor (n : ℝ) (by positivity)
  have hhi := harmonic_le_one_add_log n
  have ha : z.re * (↑(harmonic n) - log n) ≤ ‖z‖ :=
    (mul_le_mul_of_nonneg_right (Complex.re_le_norm z) (sub_nonneg.mpr hlo)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by linarith))
  rw [gamma_limit_prod, norm_div, norm_mul, norm_prod,
    Complex.norm_natCast_cpow_of_pos hn, rpow_def_of_pos (by positivity)]
  calc
    _ ≤ exp ‖z‖ * (∏ i ∈ range n, exp (z.re * ((i+1 : ℕ) : ℝ)⁻¹ +
        ‖z‖^2 / 2 * (((i+1 : ℕ) : ℝ)^2)⁻¹)) / exp (log n * z.re) := by
      apply div_le_div_of_nonneg_right _ (exp_pos _).le
      exact mul_le_mul (by linarith [add_one_le_exp ‖z‖])
        (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => gamma_factor_bound z i))
        (prod_nonneg (fun _ _ => norm_nonneg _)) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_sum, ← exp_add, ← exp_sub, exp_le_exp, sum_add_distrib, ← mul_sum,
        ← mul_sum, hu]
      linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ ‖z‖^2 / 2 by positivity)]

/-- A quadratic bound from Euler's limit, valid also at the zeros of 1/Γ. -/
theorem reciprocal_gamma_growth : QuadraticGrowth (fun z => (Complex.Gamma z)⁻¹) := by
  have hs := reciprocalSum_nonneg
  refine ⟨2 + reciprocalSum, by positivity, fun z => ?_⟩
  change ‖(Complex.Gamma z)⁻¹‖ ≤ _
  by_cases hz : Complex.Gamma z = 0
  · rw [hz, inv_zero, norm_zero]
    exact (exp_pos _).le
  have h := ((Complex.GammaSeq_tendsto_Gamma z).inv₀ hz).norm
  refine (le_of_tendsto h ((eventually_gt_atTop 0).mono fun n hn =>
    gamma_limit_estimate z hn)).trans (exp_le_exp.mpr ?_)
  nlinarith [norm_nonneg z, mul_nonneg hs (norm_nonneg z), mul_nonneg hs (sq_nonneg ‖z‖)]

end Selberg
