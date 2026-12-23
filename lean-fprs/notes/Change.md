# Module Change (and Contract): notes

Status 22 Dec 2026, 20:15: **done.** `lake build SelbergFPRS.Change` and `lake build SelbergFPRS.Contract`
succeed in ws/a_Change on cpu162 (against stubs/Euler.lean). No `sorry` in Change*/Contract* files;
the only `sorryAx` in `change_bounds`, `z0_bounds`, `fixed_point` comes from the Euler stub
(checked with a dependency walk, scratch/Sorry.lean in the workspace: the constants that use `sorryAx`
directly are exactly `localCoeff_zero/one/two/at_zero/abs_le/lip`, `eta_isSign`, `eulerCoeff_zero`,
`mass_bound`, all in Euler).

## Files changed

Only `SelbergFPRS/Change/Diff.lean` and `SelbergFPRS/Change/Initial.lean`. Change.lean, the other
Change/*.lean, Contract.lean and Contract/*.lean are unchanged from d4 (modulo the rename).

## What changed (following §13.3, Lemma 13.2 and the bullets after it)

- `localCoeff t` → `localCoeff (eta p) t` in `euler_eq_mf`, `euler_eq_prod`, `local_A`, `w_le_g`,
  `w_le_three`, `Setup0.z0_le`; `localCoeff_abs_le` / `localCoeff_lip` get `eta_isSign p`
  (Lemma 13.2 (a), (b)).
- New lemmas in Diff.lean (Lemma 13.2 (c), from (13.4) = `localCoeff_at_zero`):
  `fprs_lc0_abs_le : |A_j(χ(p),0)| ≤ 1_{4∣j}`, `fprs_lc0_abs_le_one : |A_j(χ(p),0)| ≤ 1`,
  `fprs_lc0_eq_zero : ¬4∣j → A_j(χ(p),0) = 0`. They replace every use of d4's `A_j(0) = 1_{4∣j}`:
  - `local_A`, non-𝒬 primes: the majorant `g(q^j) = 1_{4∣j}` dominates (bullet 2).
  - `w_le_three`, case `n = k⁴q`: d4 had `∏u = c_q`, `∏v = c'_q`; now `∏u = c_q·L`, `∏v = c'_q·L`
    with the same `L = a(k⁴)`, `|L| ≤ 1`, so `|w_n| ≤ |c_q − c'_q|` (bullet 3).
  - `w_le_three`, cube-free composite `r`: the bound `|u_p| ≤ δ^0·1` at non-𝒬 primes is now `≤`
    rather than `=` (bullet 3).
  - `z0_le` (Lemma 8.2, first iterate): `|z(0)_{k⁴}| ≤ 1 = 1_{n=k⁴}` instead of `= 1` (bullet 4);
    the other non-block factors use `|·| ≤ 1`.
- Contract needed no change: it uses the local coefficients only through the Change interface and
  `mass_bound`.

## Departures from the paper's proof

None. The d4 constants stand (83/1000, ζ(4) − 1 = π⁴/90 − 1 in `change_bounds`). `a(2^j) = 0`
(`eta_two`) is not needed: the bound `|a(k⁴)| ≤ 1` covers p = 2 too.

## Build

Change: 70 s wall (Change files only; 41 min CPU). Contract: 42 s wall. Logs on cpu162:
ws/a_Change/b2_Change.log, b2_Contract.log.
