# Module Euler (FPRS variant): notes

Status 22 Dec 2026: **done.** `lake build SelbergFPRS.Euler` succeeds on cpu162 (ws/a_Euler), no
`sorry`; `#print axioms` for all 18 interface theorems of `SelbergFPRS/Euler.lean` gives
`[propext, Classical.choice, Quot.sound]`. The interface statements are unchanged (diff against
`stubs/Euler.lean` shows only `sorry` → proof term). Only warnings: the deprecations of
`if_pos`/`if_neg` that d4 already had.

## Files

- `SelbergFPRS/Euler/Local.lean`: rewritten for `Q_{t,e} = 1 - tX - etX^3 + eX^4`, `e ∈ {-1,0,1}`.
  New: `eta_sign`, `eta_abs_le`, `eta_two_aux`, `eta_three`, `sign_abs_le`, `local_factor`
  (the `Fin 4` form of Lemma 13.1). `lc_*`, `Qpoly`, `Pser`, `Aser`, `local_data`, `lc_abs_le(_pow)`,
  `lc_lip`, `lc_hasSum`, `local_log` take the extra `e` and a sign hypothesis
  `e = -1 ∨ e = 0 ∨ e = 1` (definitionally `IsSign e`). The power-series machinery (`rootPS`, …) is
  unchanged from d4.
- `Mult.lean`: `localCoeff (eta p) (c p)`; `loc_rec`, `loc_sum_le` take `|e| ≤ 1`. The majorant
  `bloc t x = |t|x + |t|x^3 + x^4` is unchanged (it dominates `|t|x + |e||t|x^3 + |e|x^4`).
- `Mass.lean`: unchanged (Lemma 7.2 with d4's constants and proof).
- `Axioms.lean`: Euler factor now `Q_{c_p,χ(p)}(x)^{-1}`; nontriviality via `a(81)`.
- `Euler.lean`: `sorry`s replaced by the `EulerAux` lemmas; no statement touched.

## Departures from the paper's proof (for the coordinator)

1. **Lemma 13.1, unit roots.** The paper uses the real factorizations (13.4). The Lean keeps the
   d4 formalization's proof of Lemma 7.1 (which already departed from the paper in the same way):
   the Blaschke identity `|1 - tX|^2 - |X - t|^2 = (1 - t^2)(1 - |X|^2)` together with
   `Q_{t,e}(X) = (1 - tX) + eX^3(X - t)` excludes roots in `|X| < 1` when `e^2 = 1`, and the
   reciprocity `X^4 Q_{t,e}(1/X) = e Q_{t,e}(X)` excludes `|X| > 1`. Works for the closed range
   `|t| ≤ 1` (the paper states `|c| < 1`; the interface asks `|t| ≤ 1`, and the argument is the same).
2. **The sign `e = 0` (the prime 2).** The paper says the Euler factor at 2 is `1` (since `c_2 = 0`).
   The frozen interface (`localCoeff_abs_le`, `localCoeff_lip`, `localCoeff_hasSum` with `IsSign e`,
   and `selberg_of_theta` for arbitrary `c` with `|c_n| ≤ 1`) needs `Q_{t,0} = 1 - tX` with any
   `|t| ≤ 1`. Handled uniformly: the inverse roots are `t, 0, 0, 0` (the roots of
   `X^4 Q(1/X) = X^3(X - t)`), all of modulus `≤ 1`, and every bound of Lemma 13.1 and (S4), (S5)
   uses only `|α| ≤ 1`. Bounds (13.2), (13.3) thus also hold at `e = 0`.
3. **Theorem 1.2 (iv), `F ≠ 1`.** d4 used `a(16) = A_4(0) = 1`; now `a(16) = 0` (factor at 2 is
   `1`). The Lean uses `a(81) = A_4(χ(3), 0) = -χ(3) = 1` (`c_3 = 0` since `3 ≤ Y` and 3 is not a
   block prime). The paper's §10 (iv) just says `F ≠ 1`; fine. Note for the paper: the outline remark
   at line 383 of `selberg-d4.tex` ("`c_2 = 0` forces `a(16) = 1`") is about Theorem 1.2 only; for
   `F_χ` the analogue would be `a(81) = 1`.
4. **Lemma 7.2 constants.** Unchanged from d4 Lean (`∑ p^{-4κ} ≤ ∑ p^{-3} ≤ 5/24` rather than
   `ζ(4κ)`; `∑ b_p ≤ B0 < 1/2`, mass `< 2`). The local majorant is the same because `|χ(p)| ≤ 1`,
   in line with §13.3 ("the factor ζ(4κ) stands").

## Build

On cpu162, `tools/rbuild.sh Euler SelbergFPRS.Euler`: ≈ 55 s wall for Local+Mult+Mass+Axioms+Euler
(each file 7–9 s). Axiom check: a scratch file importing `SelbergFPRS.Euler` with `#print axioms`
for each interface theorem (kept only in the remote workspace `ws/a_Euler/check/euler_axioms.lean`).
