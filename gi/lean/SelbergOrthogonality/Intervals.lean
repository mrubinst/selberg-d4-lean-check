module

public import SelbergOrthogonality.PrimePairing
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # Counting primes in intervals -/

noncomputable section
open Real Filter Finset
namespace Selberg

/-- This is only used to obtain the short interval estimates below. -/
def PrimeError : Prop :=
  (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] fun x => x ^ (7/10 : ℝ)

/-- Throughout the arithmetic estimates, an interval is open on the left. -/
def window (x y : ℝ) := primesTo y \ primesTo x

@[simp] theorem mem_window {x y : ℝ} {p : ℕ} :
    p ∈ window x y ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
  rw [window, Finset.mem_sdiff, mem_primesTo, mem_primesTo]
  exact ⟨fun h => ⟨h.1.1, lt_of_not_ge (fun h' => h.2 ⟨h.1.1,h'⟩), h.1.2⟩,
    fun h => ⟨⟨h.1, h.2.2⟩, fun h' => h.2.1.not_ge h'.2⟩⟩

theorem primesTo_mono : Monotone primesTo := by
  intro x y h p hp
  obtain ⟨hp, hpx⟩ := mem_primesTo.mp hp
  exact mem_primesTo.mpr ⟨hp, hpx.trans h⟩

theorem sum_window {M : Type*} [AddCommGroup M] (f : ℕ → M) {x y : ℝ} (h : x ≤ y) :
    ∑ p ∈ window x y, f p = ∑ p ∈ primesTo y, f p - ∑ p ∈ primesTo x, f p := by
  exact eq_sub_of_add_eq (sum_sdiff (primesTo_mono h))

theorem theta_eq (x : ℝ) : Chebyshev.theta x = ∑ p ∈ primesTo x, log p := by
  unfold Chebyshev.theta primesTo
  rw [show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by ext n; simp; omega]

theorem log_double {x y : ℝ} (hx : 2 ≤ x) (hy : y ≤ 2*x) (hy' : 0 < y) :
    log y ≤ 2 * log x := by
  have hx' : 0 < x := by linarith
  calc
    _ ≤ log (2*x) := log_le_log hy' hy
    _ = log 2 + log x := log_mul two_ne_zero hx'.ne'
    _ ≤ _ := by linarith [log_le_log zero_lt_two hx]

theorem log_rpow_small (k : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, log x ^ k ≤ c * x ^ a := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (k:ℝ) ha).def hc),
    eventually_ge_atTop 1] with x hx hx'
  rw [Real.rpow_natCast, norm_of_nonneg (pow_nonneg (log_nonneg hx') _),
    norm_of_nonneg (rpow_nonneg (zero_le_one.trans hx') _)] at hx
  exact hx

theorem PrimeError.theta_bounds (h : PrimeError) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ^ (7/10 : ℝ) ≤ y-x → y ≤ 2*x →
      (y-x)/2 ≤ Chebyshev.theta y - Chebyshev.theta x ∧
      Chebyshev.theta y - Chebyshev.theta x ≤ 2*(y-x) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h.def (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop 2] with x hx hx' y hy hy'
  have hx0 : 0 < x := by linarith
  have hxy : x ≤ y := by linarith [rpow_nonneg hx0.le (7/10)]
  have h₁ : y ^ (7/10 : ℝ) ≤ 2 * x ^ (7/10 : ℝ) := by
    refine (rpow_le_rpow (hx0.le.trans hxy) hy' (by norm_num : (0:ℝ) ≤ 7/10)).trans ?_
    rw [mul_rpow zero_le_two hx0.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le one_le_two (by norm_num))
      (by positivity)
  have hxE := hX x hx
  have hyE := hX y (hx.trans hxy)
  rw [Real.norm_eq_abs, norm_of_nonneg (rpow_nonneg hx0.le _)] at hxE
  rw [Real.norm_eq_abs, norm_of_nonneg (rpow_nonneg (hx0.le.trans hxy) _)] at hyE
  constructor <;> linarith [abs_le.mp hxE, abs_le.mp hyE]

theorem PrimeError.count (h : PrimeError) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ^ (7/10 : ℝ) ≤ y-x → y ≤ 2*x →
      (y-x)/(4 * log x) ≤ ((window x y).card : ℝ) ∧
        ((window x y).card : ℝ) ≤ 2*(y-x)/log x := by
  filter_upwards [h.theta_bounds, eventually_ge_atTop 2] with x hx h2 y hy hy'
  have hx' : 0 < x := by linarith
  have hlog := log_pos (show 1 < x by linarith)
  have hxy : x ≤ y := by linarith [rpow_nonneg hx'.le (7/10)]
  have he := hx y hy hy'
  rw [theta_eq, theta_eq, ← sum_window _ hxy] at he
  have hl := sum_le_sum (s := window x y) (f := fun _ => log x)
    (g := fun p : ℕ => log p) fun p hp => log_le_log hx' (mem_window.mp hp).2.1.le
  have hu := sum_le_sum (s := window x y) (f := fun p : ℕ => log p)
    (g := fun _ => 2*log x) fun p hp =>
      log_double h2 ((mem_window.mp hp).2.2.trans hy')
        (hx'.trans (mem_window.mp hp).2.1)
  rw [sum_const, nsmul_eq_mul] at hl hu
  rw [div_le_iff₀ (by positivity), le_div_iff₀ hlog]
  constructor <;> linarith

end Selberg
