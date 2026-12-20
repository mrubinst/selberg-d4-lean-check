# Euler module: notes

Status (20 Dec 2026): **done**. Every interface theorem of `SelbergD4/Euler.lean` is proved, with no `sorry`.
`#print axioms` gives `[propext, Classical.choice, Quot.sound]` for all of them except `mass_bound` and
`diag_bounded`, which also list `sorryAx`. That comes only from the Primes interface `block_mem`, a
black box (sorry) in this workspace.
Build: `tools/rbuild.sh Euler` takes about 25 s on cpu162 (each file about 7–8 s).

## Files
- `SelbergD4/Euler.lean`: the interface theorems, each a one-line call to `SD4.EulerAux`.
- `SelbergD4/Euler/Local.lean`: the recursion (`lc_zero` … `lc_three`, `lc_at_zero`). Lemma 7.1
  (`no_root_inside`, `unit_roots`, Blaschke identity as in d10, with X^3 in place of X^9). Power
  series `rootPS` = product of geometric series, with coefficient bounds `(k+1)^|s|` and
  `multichoose |s| k` (hockey stick `sum_antidiagonal_multichoose`). `exists_roots` / `local_data`
  (4 unit roots), `Aser t * Pser t = 1`. `lc_abs_le` (7.1) uses binom(k+3,3) = multichoose 4 k;
  `lc_abs_le_pow` uses (k+1)^4.
  `lc_lip` ((7.15) integrated) is proved exactly, without the mean value theorem:
  `Aser t - Aser t' = C(t-t') · R · (X - X^3)` with `R = Aser t · Aser t' = rootPS (s+s')` (8 unit
  roots), so |coeff| ≤ binom(j+6,7) + binom(j+4,7) ≤ 2 binom(j+7,7). Also `lc_hasSum` and
  `local_log` (|b(j)| ≤ 4).
- `SelbergD4/Euler/Mult.lean`: `ec_zero/one/prime_pow/prime/mul` (`ec_mul` without nonzero
  hypotheses: the case of 0 is handled separately) and `ec_abs_le` (|a(n)| ≤ d(n)^4).
  There is a majorant recursion `loc_sum_le`: ∑|A_k(t)|x^k ≤ 1/(1-b), with b = |t|x + |t|x^3 + x^4.
  `euler_partial_le` gives ∑_{n<M}|a(n)|n^{-κ} ≤ 1/(1-B) whenever ∑_{p<M} b_p ≤ B < 1 (from d10
  Mult.lean).
- `SelbergD4/Euler/Mass.lean`: Lemma 7.2. In place of ζ(4κ) < 1.083 it uses the cruder
  ∑_p p^{-4κ} ≤ ∑_p p^{-3} ≤ 1/8 + 1/12 (a telescoping `phi`). Every prime with c_p ≠ 0 is ≥ 100,
  so x_p^2 ≤ 1/100. The block part of ∑|c_p|p^{-κ} is ≤ P^{β-κ} ≤ 1/100, so
  ∑_p b_p ≤ B0 = 1.01·0.26 + 5/24 ≈ 0.471 < 1/2, and ‖a‖ ≤ 1/(1-B0) ≈ 1.89 < 2. The sup part
  uses Gu–Iskander's `divisor_bound` with ε = 1/2000 and |a(n)| ≤ d(n)^4, so C₀ = 5/2 + C^4.
  `Good Y` collects the large-Y conditions: block_mem, P ≥ 100, P^{β-κ} ≤ 1/100, Y ≥ 100.
- `SelbergD4/Euler/Axioms.lean`: `selberg_of_theta_aux` (Gu–Iskander's `theta_continuation` with
  k = 2, q = qY; `theta_eq` matches `freq 2 q n = q n^{1/2}` with `Gt`) and `diag_aux`:
  diag ≤ ∑|c_p|p^{-κ} ≤ 0.26 for all x, and a(16) = A_4(c_2) = A_4(0) = 1 ≠ 0 = (1 : ArithmeticFunction) 16.

## Interface remarks
None of the interfaces needed changing. The hypothesis `δ ≤ 1/4` is what makes ∑ b_p < 1/2 work.
Only warnings remain: deprecated `if_pos`/`if_neg` names, the same as in d10.
