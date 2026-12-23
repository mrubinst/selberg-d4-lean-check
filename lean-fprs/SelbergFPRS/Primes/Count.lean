import SelbergFPRS.Params
import SelbergOrthogonality.Intervals

/-!
# Primes in short intervals from a bound on `ϑ(x) - x` (elementary part)

Everything here is conditional on `ThetaError`: `ϑ(x) - x = o(x^{101/200})`, where `ϑ` is
Chebyshev's function. The exponent `101/200 = 1/2 + 1/200` lies strictly between `1/2` (what the
Riemann hypothesis gives, up to logarithms) and `θ₂ = 51/100` of (2.1). The hypothesis is
discharged in `SelbergFPRS/Primes.lean` from the Lean proof of RH. This file does not import RH.
Adapted from the degree-10 formalization `SelbergD10/Primes/Count.lean`.
-/

noncomputable section
open Real Filter Finset

namespace SF

/-- The input from the Riemann hypothesis: `ϑ(x) - x = o(x^{101/200})`. -/
def ThetaError : Prop :=
  (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] fun x => x ^ (101 / 200 : ℝ)

/-- For `x, h ≥ 0`, the primes in `primesIn x h` are exactly those in `(x, x + h]`. -/
theorem mem_primesIn {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) {p : ℕ} :
    p ∈ primesIn x h ↔ p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + h := by
  rw [primesIn, mem_filter, mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith)]
  tauto

theorem primesIn_eq_window {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
    primesIn x h = Selberg.window x (x + h) := by
  ext p
  rw [mem_primesIn hx hh, Selberg.mem_window]

/-- (2.1) for `e > 0` (used with `e = min ε 1`), from `ThetaError`. With `y = u + H`:
`ϑ(y) - ϑ(u) ≥ H - (e/12)(u^a + y^a) ≥ (1 - e/2) H` (`a = 101/200`, `u^a ≤ u^{θ₂} ≤ 2H`), and
`ϑ(y) - ϑ(u) ≤ (π(y) - π(u)) log y ≤ (π(y) - π(u)) (log u + log 2)`; finally
`(1 - e)(log u + log 2) ≤ (1 - e/2) log u` once `log u ≥ 2/e`. -/
theorem ThetaError.short_interval_aux (hE : ThetaError) {e : ℝ} (he : 0 < e) :
    ∀ᶠ u : ℝ in atTop, ∀ H : ℝ, 1 / 2 * u ^ θ₂ ≤ H → H ≤ u →
      (1 - e) * H / Real.log u ≤ (primeCountIn u H : ℝ) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hE.def (show (0 : ℝ) < e / 12 by positivity))
  filter_upwards [eventually_ge_atTop X, eventually_ge_atTop (exp (2 / e)),
    eventually_ge_atTop 1] with u huX hue hu1 H hH hHu
  have hu0 : 0 < u := by linarith
  have hlog : 2 / e ≤ Real.log u := by
    rw [← Real.log_exp (2 / e)]; exact Real.log_le_log (exp_pos _) hue
  have hL0 : 0 < Real.log u := lt_of_lt_of_le (by positivity) hlog
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  set y := u + H with hy_def
  have huy : u ≤ y := by linarith
  have hy2 : y ≤ 2 * u := by linarith
  -- `u^a ≤ 2H` and `y^a ≤ 2 u^a`, with `a = 101/200`
  have hua : u ^ (101 / 200 : ℝ) ≤ 2 * H := by
    have : u ^ (101 / 200 : ℝ) ≤ u ^ θ₂ := rpow_le_rpow_of_exponent_le hu1 (by norm_num [θ₂])
    linarith
  have hya : y ^ (101 / 200 : ℝ) ≤ 2 * u ^ (101 / 200 : ℝ) := by
    refine (rpow_le_rpow (hu0.le.trans huy) hy2 (by norm_num : (0 : ℝ) ≤ 101 / 200)).trans ?_
    rw [mul_rpow zero_le_two hu0.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le one_le_two (by norm_num))
      (by positivity)
  have huE := hX u huX
  have hyE := hX y (huX.trans huy)
  rw [Real.norm_eq_abs, norm_of_nonneg (rpow_nonneg hu0.le _)] at huE
  rw [Real.norm_eq_abs, norm_of_nonneg (rpow_nonneg (hu0.le.trans huy) _)] at hyE
  have hth : (1 - e / 2) * H ≤ Chebyshev.theta y - Chebyshev.theta u := by
    have := abs_le.mp huE; have := abs_le.mp hyE
    have h1 : e / 12 * y ^ (101 / 200 : ℝ) ≤ e / 12 * (2 * u ^ (101 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_left hya (by positivity)
    have h2 : e / 12 * u ^ (101 / 200 : ℝ) ≤ e / 12 * (2 * H) :=
      mul_le_mul_of_nonneg_left hua (by positivity)
    linarith
  -- the sum over the window
  rw [Selberg.theta_eq, Selberg.theta_eq, ← Selberg.sum_window _ huy] at hth
  have hsum := sum_le_sum (s := Selberg.window u y) (f := fun p : ℕ => Real.log p)
    (g := fun _ => Real.log y) fun p hp =>
      Real.log_le_log (hu0.trans (Selberg.mem_window.mp hp).2.1) (Selberg.mem_window.mp hp).2.2
  rw [sum_const, nsmul_eq_mul] at hsum
  have hly : Real.log y ≤ Real.log u + Real.log 2 := by
    calc Real.log y ≤ Real.log (2 * u) := Real.log_le_log (by linarith) hy2
      _ = Real.log 2 + Real.log u := Real.log_mul two_ne_zero hu0.ne'
      _ = Real.log u + Real.log 2 := add_comm _ _
  have hcount : primeCountIn u H = (Selberg.window u y).card := by
    unfold primeCountIn; rw [primesIn_eq_window hu0.le hH0]
  rw [hcount, div_le_iff₀ hL0]
  set K : ℝ := ((Selberg.window u y).card : ℝ) with hK
  set L := Real.log u with hL
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' := Real.log_two_lt_d9
  -- `(1 - e/2) H ≤ K (L + log 2)`
  have hupper : (1 - e / 2) * H ≤ K * (L + Real.log 2) := by
    have := mul_le_mul_of_nonneg_left hly hK0
    linarith
  -- `(1 - e) log 2 ≤ (e/2) L`
  have hA : (1 - e) * Real.log 2 ≤ e / 2 * L := by
    rw [div_le_iff₀ he] at hlog
    have := mul_nonneg he.le hl2.le
    nlinarith
  have hB : (1 - e) * H * (L + Real.log 2) ≤ (1 - e / 2) * H * L := by
    have := mul_le_mul_of_nonneg_left hA hH0
    linarith
  have hC : (1 - e / 2) * H * L ≤ K * (L + Real.log 2) * L :=
    mul_le_mul_of_nonneg_right hupper hL0.le
  by_contra hlt
  push Not at hlt
  have := mul_lt_mul_of_pos_right hlt (show 0 < L + Real.log 2 by linarith)
  linarith

/-- (2.1), from `ThetaError`: for every `ε > 0`, for large `u` and `½ u^{θ₂} ≤ H ≤ u`,
`π(u + H) - π(u) ≥ (1 - ε) H / log u`. -/
theorem ThetaError.short_interval (hE : ThetaError) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in atTop, ∀ H : ℝ, 1 / 2 * u ^ θ₂ ≤ H → H ≤ u →
      (1 - ε) * H / Real.log u ≤ (primeCountIn u H : ℝ) := by
  intro ε hε
  filter_upwards [hE.short_interval_aux (lt_min hε one_pos),
    eventually_gt_atTop 1] with u hu hu1 H hH hHu
  refine le_trans ?_ (hu H hH hHu)
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg hu1.le)
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) hH0

end SF
