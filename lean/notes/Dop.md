# Dop module notes

Status (2026-12-20): **done**. `SelbergD4/Dop.lean` (554 lines) builds on cpu162
(`tools/rbuild.sh Dop`, the module itself ~13 s) with no `sorry`. `#print axioms` on the five
interface theorems: `Dw_measurable`, `ordinary_measurable` → `[propext, Classical.choice, Quot.sound]`;
`Dw_props`, `taylor_D`, `Dseq_bound` additionally show `sorryAx`, coming only from the
`short_interval` stub of Primes (used in `Dw_props`; the other two use `Dw_props`).

Layout (all in `SelbergD4/Dop.lean`, helpers in namespace `SD4.DopAux`):
- `mem_primesIn`, `fmean_bounds`, `win1_sub`, `win2_sub`, `sum_ite_mem_of_subset`
  (generic in the `Decidable` instance, because `Dw` is defined under `open Classical`).
- `Dapp_eq`: `D_x φ = (1+λ)/|W₁| Σ_{W₁} φ - λ/|W₂| Σ_{W₂} φ` for `x ≥ Y` (4.4).
- `core`: all conclusions of `Dw_props` after the first three, from `x > 1` and the two window
  counts `≥ 0.99 h / log x` ((4.5), (4.6)).
- `Dw_props`: `short_interval` with `ε = 1/200`; `Y ≥ max U X`, where `X` gives `x > 1`,
  `101 x^{θ₂} ≤ x`, `log x ≥ 198 log 2` (needed for `log(x+100h) ≤ log 2 + log x` in window 2).
- `le_of_hasDerivAt_nonneg` (MVT), `taylor2`: `|φ(a) + (t-a)φ'(a) - φ(t)| ≤ M (t-a)²/2`
  by two monotonicity arguments (no `taylor_mean_remainder`); `taylor_D` (4.8) from it.
- Measurability: `measurable_primesIn_comp` (any `G (primesIn (a x) (b x))` is measurable,
  via `ℕ × ℕ` countable + `Measurable.nat_floor`), then `ordinary_measurable'`, `thE`, `hl`,
  `lam`, `Dw_measurable'`.
- `Dseq_bound` (4.7): finite-partial-sum bound (`summable_of_sum_le`, `Real.tsum_le_of_sum_le`),
  swap with `Finset.sum_comm`, `p > n ⇒ p^{-κ} ≤ n^{-κ}`.

Cosmetic: this Mathlib marks `if_pos`/`if_neg`/`if_false` deprecated (warnings only).

No interface problems found.
