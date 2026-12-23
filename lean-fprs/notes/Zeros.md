# Module Zeros (FPRS variant): notes

Workspace: cpu162 `/tmp/mrubinst_claude_fprslean/ws/a_Zeros` (uses `stubs/Euler.lean`).
Interface `SelbergFPRS/Zeros.lean` (`real_zero`): statement unchanged, proof unchanged
(`Zeros.real_zero_main`).

## What changed and why

Only `Zeros/Coeffs.lean`, `Zeros/Assemble.lean` and one line of `Zeros/Final.lean` changed.
Basic, Pair, PairInt, Remainder, Value are the d4 files (renamed only).

New coefficient values below `Y` (Lemma 13.2 (c), (13.4)): `a(m^4) = λ(m)`,
`a(q m^4) = c_q λ(m)`, with `λ` completely multiplicative, `λ(p) = -χ(p)`, `λ(2) = 0`.

- `Coeffs.lean`
  - new `lamF m = ∏_{p^j ∥ m} (-eta p)^j`, with `lamF_abs_le` (|λ| ≤ 1, from `eta_isSign`),
    `lamF_one`, `lamF_two` (from `eta_two`), `abs_lam_term_le`.
  - `a_fourth`: `a(m^4) = lamF m` (was `1`); `a_qfourth`: `a(q m^4) = c_q lamF m` (was `c_q`).
    `a_support` unchanged (uses only the zero pattern of `localCoeff_at_zero`).
  - `Zq Y q σ = ∑_{m ∈ Mset Y q} λ(m) m^{-4σ}` (truncations of `Z(4σ)`, (13.5)).
    `Ssum_eq` (S = Z₁ + Σ c_q q^{-σ} Z_q) has the same statement.
  - removed `Zq_nonneg`, `Zq_le_one`, `one_le_Zq` (false with signs). New:
    `third_le_Zq : 2 ≤ Y → 1/2 ≤ σ → 1/3 ≤ Zq Y 1 σ`
    (λ(1)=1, λ(2)=0, |λ| ≤ 1, `∑_{m≥3} m^{-2} ≤ 2/3` by Mathlib `sum_Ioo_inv_sq_le`).
  - `Zq_le_tsum` → `abs_Zq_le_tsum` (|Z_q(s)| ≤ ∑ m^{-4s}); `Zq_diff` now bounds
    `|Z₁ - Z_q|` (majorant `∑ m^{-4σ}`, as §13.3 says).
  - `S_ge` now: `Z₁(1+Σ) + Σ·T ≤ S` given `|Z₁ - Z_q| ≤ T` on the block (d4: `Z₁(1+Σ) ≤ S`
    used `0 ≤ Z_q ≤ Z₁`); `S_le`, `S_abs` take `|·|` hypotheses.
- `Final.lean`: `hS2` uses `abs_Zq_le_tsum`; docstring `S(σ₊) ≥ 1/3 - o(1)`.
- `Assemble.lean`: new `CoefHyp.tails` (the d4 tail bound of `S_minus`, factored out, now also
  used at σ₊), `Tt_nonneg`, `Tt_tendsto`. `S_plus`: `S(57/100) ≥ (1-u)/3 - uT`
  (d4: `≥ 1 - u`); `S_minus`: `S(53/100) ≤ (1 - 2^{-0.53}v)/3 + vT` (d4: `1 - 2^{-0.53}v + vT`).
  `ev_plus`, `ev_minus` adjusted constants (Err < 1/12, u, T < 1/4; Err < 1, T < k/12, ku ≥ 6).
  Structure unchanged: sign change at 53/100 and 57/100, IVT.

## Departures from the paper's proof

1. (As in d4) the Lean works at real σ with the truncated sums `Z_q` in place of `Z(4s)`;
   it never completes them to `Z(4s)`.
2. The positivity of the main term is via the lower bound `Z₁(σ) ≥ 1 - ∑_{3≤m≤Y} m^{-2} ≥ 1/3`
   for the truncated sum (using λ(2) = 0 and |λ| ≤ 1), in place of
   `|1/Z(4s)| ≤ ∏(1+p^{-4σ}) ≤ ζ(4σ) ≤ ζ(2)` of (13.7). Same role (a positive constant lower
   bound for the `Z` factor at σ ≥ 1/2); the constant is 1/3 instead of 1/ζ(2) ≈ 0.61.
3. At σ₊ = 57/100 the d4 Lean used `Z_q ≤ Z₁` (positive terms) and needed no tail bound; now
   the tails `|Z₁ - Z_q| ≤ T → 0` are used at σ₊ as well as at σ₋ (this is what the paper does:
   it completes both sums, with tails bounded by `∑ k^{-4σ}`).

## Status

22 Dec 2026, build b2 on cpu162 (workspace a_Zeros, Euler stub): `lake build SelbergFPRS.Zeros`
succeeds (Coeffs 9.8 s, Final 10 s, Assemble 11 s, Zeros 6 s). No `sorry` in Zeros files; the only
`declaration uses sorry` warnings are the 18 in the Euler stub. `#print axioms SF.real_zero` =
`[propext, sorryAx, Classical.choice, Quot.sound]`, the `sorryAx` coming from the stub
(e.g. `SF.Zeros.ev_minus`, which uses no Euler lemma, gives the three standard axioms).
Euler lemmas used by Zeros: `eta_isSign`, `eta_two`, `localCoeff_at_zero`, `localCoeff_one`,
`eulerCoeff_zero`, `eulerCoeff_mul`, `eulerCoeff_prime_pow`, `mass_bound`, `selberg_of_theta`.
Done; re-check axioms once the real Euler is in place.
