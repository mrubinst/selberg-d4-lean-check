import SelbergFPRS.Params
import SelbergFPRS.Primes.Count
import Main
import RHPrimeError.Epsilon

/-!
# Primes in short intervals (2.1) and the planted block (3.2), (7.4)–(7.5)

Module **Primes**. (2.1) is derived from the Riemann hypothesis for `ζ`, proved in Lean in
`lsernau/grh-lean` (`grh-compact`, `import Main` gives `riemannHypothesis`), via `RHPrimeError`
(`ϑ(x) - x = O(√x log² x)`), exactly as in the degree-10 formalization
(`../lean/SelbergD10/Primes.lean`, `../lean/SelbergD10/Primes/Count.lean`).
The elementary deduction of (2.1) from `ϑ(x) - x = o(x^{101/200})` is in
`SelbergFPRS/Primes/Count.lean`.
-/

noncomputable section
open Real Filter

namespace SF

/-- `ϑ(x) - x = o(x^{1/2 + 1/200})`, from the Riemann hypothesis. -/
theorem thetaError : ThetaError := by
  have h := (chebyshev_theta_sub_isBigO_sqrt_mul_log_sq_of_riemannHypothesis
    riemannHypothesis).trans_isLittleO
      (RHPrimeError.sqrt_mul_log_pow_isLittleO_rpow 2 (by norm_num : (0 : ℝ) < 1 / 200))
  rw [show (1 / 2 : ℝ) + 1 / 200 = 101 / 200 by norm_num] at h
  exact h

/-- (2.1): for every `ε > 0`, for large `u` and `½ u^{0.51} ≤ H ≤ u`,
`π(u + H) - π(u) ≥ (1 - ε) H / log u`. -/
theorem short_interval :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in atTop, ∀ H : ℝ, 1 / 2 * u ^ θ₂ ≤ H → H ≤ u →
      (1 - ε) * H / Real.log u ≤ (primeCountIn u H : ℝ) :=
  thetaError.short_interval

/-- `P = Y^{4/5} → ∞`. -/
theorem Pr_tendsto : Tendsto Pr atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop

/-- The block is large: `#𝒫 ≥ P^{3/5} / (2 log P)` for large `Y`. (2.1) with `u = P`,
`H = P^{3/5}`, `ε = 1/2`. -/
theorem block_card :
    ∀ᶠ Y : ℕ in atTop, Pr Y ^ ((3 : ℝ) / 5) / (2 * Real.log (Pr Y)) ≤ ((block Y).card : ℝ) := by
  filter_upwards [Pr_tendsto.eventually (short_interval (1 / 2) (by norm_num)),
    Pr_tendsto.eventually_ge_atTop 1] with Y hY hP1
  have hP0 : 0 ≤ Pr Y := by linarith
  have h1 : 1 / 2 * Pr Y ^ θ₂ ≤ Pr Y ^ ((3 : ℝ) / 5) := by
    have : Pr Y ^ θ₂ ≤ Pr Y ^ ((3 : ℝ) / 5) :=
      rpow_le_rpow_of_exponent_le hP1 (by norm_num [θ₂])
    have : 0 ≤ Pr Y ^ θ₂ := rpow_nonneg hP0 _
    linarith
  have h2 : Pr Y ^ ((3 : ℝ) / 5) ≤ Pr Y := rpow_le_self_of_one_le hP1 (by norm_num)
  have h := hY _ h1 h2
  calc Pr Y ^ ((3 : ℝ) / 5) / (2 * Real.log (Pr Y))
      = (1 - 1 / 2) * Pr Y ^ ((3 : ℝ) / 5) / Real.log (Pr Y) := by ring
    _ ≤ _ := h

/-- The block lies in `(P, 2P]` and below `Y`, and consists of primes. -/
theorem block_mem :
    ∀ᶠ Y : ℕ in atTop, ∀ q ∈ block Y, q.Prime ∧ Pr Y < q ∧ (q : ℝ) ≤ 2 * Pr Y ∧ q < Y := by
  have hT : Tendsto (fun Y : ℕ => (Y : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually_gt_atTop 2, Pr_tendsto.eventually_ge_atTop 1] with Y hY2 hP1 q hq
  have hP0 : 0 ≤ Pr Y := by linarith
  have hH0 : 0 ≤ Pr Y ^ ((3 : ℝ) / 5) := rpow_nonneg hP0 _
  have hH : Pr Y ^ ((3 : ℝ) / 5) ≤ Pr Y := rpow_le_self_of_one_le hP1 (by norm_num)
  obtain ⟨hqp, hlt, hle⟩ := (mem_primesIn hP0 hH0).mp hq
  have hYsplit : (Y : ℝ) = Pr Y * (Y : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [Pr, ← rpow_add' (Nat.cast_nonneg (α := ℝ) Y) (show (4 : ℝ) / 5 + 1 / 5 ≠ 0 by norm_num)]
    norm_num
  have h2P : 2 * Pr Y < Y := by
    have := mul_lt_mul_of_pos_left hY2 (show 0 < Pr Y by linarith)
    linarith
  refine ⟨hqp, hlt, by linarith, ?_⟩
  exact_mod_cast (show (q : ℝ) < Y by linarith)

/-- (7.5): the prescribed coefficients tend to zero: for every `δ > 0` and large `Y`,
`|c_q| ≤ δ` for all `q`. Indeed `|c_q| ≤ P^β / #𝒫 ≤ 2 P^{β - 3/5} log P = 2 P^{-1/20} log P`. -/
theorem plant_small : ∀ δ : ℝ, 0 < δ → ∀ᶠ Y : ℕ in atTop, ∀ q : ℕ, |cPlant Y q| ≤ δ := by
  intro δ hδ
  filter_upwards [block_card, Pr_tendsto.eventually
      (Selberg.log_rpow_small 1 (by norm_num : (0 : ℝ) < 1 / 20) (by positivity : 0 < δ / 2)),
    Pr_tendsto.eventually_ge_atTop 2] with Y hcard hlog hP2 q
  unfold cPlant
  split_ifs with hq
  · have hP0 : 0 < Pr Y := by linarith
    have hL : 0 < Real.log (Pr Y) := Real.log_pos (by linarith)
    have hcpos : 0 < Pr Y ^ ((3 : ℝ) / 5) / (2 * Real.log (Pr Y)) := by positivity
    have hN : 0 < ((block Y).card : ℝ) := lt_of_lt_of_le hcpos hcard
    have hb : 0 < Pr Y ^ β := rpow_pos_of_pos hP0 _
    rw [abs_div, abs_neg, abs_of_pos hb, abs_of_pos hN, div_le_iff₀ hN]
    have hsplit : Pr Y ^ ((3 : ℝ) / 5) = Pr Y ^ β * Pr Y ^ ((1 : ℝ) / 20) := by
      rw [← rpow_add hP0]; norm_num [β]
    have h1 : Pr Y ^ β ≤ δ * (Pr Y ^ ((3 : ℝ) / 5) / (2 * Real.log (Pr Y))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity), hsplit]
      rw [pow_one] at hlog
      have := mul_le_mul_of_nonneg_left hlog hb.le
      linarith
    calc Pr Y ^ β ≤ δ * (Pr Y ^ ((3 : ℝ) / 5) / (2 * Real.log (Pr Y))) := h1
      _ ≤ δ * ((block Y).card : ℝ) := mul_le_mul_of_nonneg_left hcard hδ.le
  · simpa using hδ.le

end SF
