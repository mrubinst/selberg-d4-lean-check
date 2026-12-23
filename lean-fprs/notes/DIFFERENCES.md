# Differences between the Lean proof of Theorem 1.5 and the paper's proof (22 Dec 2026)

The rule: the Lean and the paper should prove the same statements by the same argument. For each
difference: if the Lean approach is better, change the paper (then the audit and review process);
if the paper's approach is better and feasible in Lean, redo the Lean; otherwise keep the departure,
with the user's agreement, and record it.

## New in this formalization (Section 13)

| # | Paper | Lean | Recommendation |
|---|---|---|---|
| D1 | (resolved 22 Dec) Lemma 13.1 formerly via the real factorizations (13.4) | `Euler/Local.lean`: Blaschke identity and reciprocity | **Paper changed** to the Lean argument at the user's request (new (13.4) = `eq:vroots`); retested (tests_d4_lemma131: G7, independent review, AGY audit), all clean. Lemma 7.1 still uses its factorization (not requested). |
| D2 | Factor at `2` is `1` (`c_2 = 0`, `χ(2) = 0`) | Euler lemmas allow `Q = 1 − tX` for any `|t| ≤ 1` at `η = 0` | No change: a more general lemma, used only with `t = 0`. |
| D3 | `F_χ ≠ 1` (implicit) | `a(81) = A_4(χ(3), 0) = −χ(3) = 1` (d4 Lean used `a(16) = 1`, now `0`) | No change. The paper's outline remark "c₂=0 forces a(16)=1" (l. 383) is about Theorem 1.2 and stays correct. |
| D5 | §10 / (13.6)–(13.7): complex `s`, `|1/Z(4s)| ≤ ζ(4σ) ≤ ζ(2)` | Real `σ` only (one real zero, as in d4's Lean), truncated sums `Z_q`; main term kept positive by `Z₁(σ) ≥ 1 − Σ_{m≥3} m^{-2} ≥ 1/3` | Keep (scope: the Lean proves only the real zero; the paper's bound is needed for the nonreal zeros, which are outside the formalization). |
| D6 | Axiom 2a: `Λ(s) = ∫_1^∞ Θ(t)(t^{2s}+t^{2−2s}) dt/t`, integrand bounded on strips | Absolute convergence of `∫_0^∞ t^{2s−1}Θ(t) dt` for every `s` (Mathlib strong FE pair, via `Θ(1/t) = t²Θ(t)`), then `t^{σ−1} ≤ t^{σ₁−1} + t^{σ₂−1}` | Keep, or redo with the split (feasible, more work; Gu–Iskander's library has no split formula). The two are the same fact. |
| D7 | Axiom 1a from `|a(n)| ≤ τ₄(n)` | From `Continuation.series` (which rests on the same divisor bound) | No change. |

## Inherited from the d4 Lean (listed in `../lean_d4/README.md`, "Departures from the paper's proof")

These were accepted on 20 Dec 2026 before the matching rule; some have since been taken into the
paper (the Change and Euler simplifications). The remaining ones include: the series `f = Kz − K²z + ⋯`
summed pointwise; the fixed point by coordinatewise convergence (no Banach fixed-point theorem);
`‖·‖_*` with a pointwise supremum; the Exceptional-module covering constants; Lemma 7.2 with
`Σp^{-3} ≤ 1/8 + 1/12` instead of `ζ(4κ) < 1.083` (D4); the contraction constants (1.001, 0.9);
the zeros at real σ only, with `σ = 0.53, 0.57`. Decision for the user: whether the matching rule is
applied to these as well (it would mean revisiting the d4 paper or the d4 Lean).
