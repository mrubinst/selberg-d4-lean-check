# Contract module notes

Status: **done** (20 Dec 2026). `fixed_point` is proved with no sorry in the Contract files.
`#print axioms SD4.fixed_point` shows `sorryAx` only because the interfaces of Primes, Dop,
Euler and Change are still `sorry` in this copy. Clean build of the three files on cpu162 takes
about 40 s (PB 9.5 s, Pointwise 13 s, Contract 19 s).

## Files
- `SelbergD4/Contract/PB.lean`: `PB f M` = `|f n| ≤ M` for all n and every finite partial sum of
  `∑ |f n| n^{-κ}` is `≤ M`. Gives `WSummable`, `wnorm ≤ M`, `prnorm ≤ M`. Closed under `+` and
  under pointwise limits (`PB.of_tendsto`). Also `admissible_iff`, `PB_prnorm_sub`, and the facts
  `wnorm_nonneg`, `prnorm_nonneg`, `innorm_nonneg`.
- `SelbergD4/Contract/Pointwise.lean`: (8.1) as `Dseq_pointwise`:
  for large Y, prime p > Y, M₁, M₂ ≥ 0 with `IntHyp Y z p θᵢ Mᵢ` (interval sums of `[Y ≤ n]|z n|`
  over `Ioc ⌊X - p^θ⌋₊ ⌊X⌋₊` with `p/2 ≤ X - p^θ`, `X ≤ p` are `≤ Mᵢ p^θ / log p`) we get
  `|Dseq Y z p| ≤ 1.001 · (10100/9801) (M₁ + M₂)`. Route: split each n by `thE n` and by window
  (win1: weight ≤ (100/99) log n/(0.99 n^θ); win2: ≤ (1/99)…, both from `Dw_props`); the
  contributing set of each (θ, window) has diameter < p^θ (`interval_sum_le`, X = its max);
  `log n / n^θ ≤ 1.001 log p / p^θ` (`weight_le`) using `101101 p^{θ₂} ≤ p`.
- `SelbergD4/Contract.lean`: `const_812` (the constant (8.12), with the 1.001 factor, is ≤ 0.88,
  via `Real.pi_lt_d4`), `PB_of_split` (Tz = -Dz + ρ), and `fixed_point`:
  δ = min(1/4, 1/(1000 C₁)); for large Y, `C⁺ Y^{-0.996}(C₀ + C₁) ≤ δ/1000`; first iterate
  `PB (T z(0)) (δ/10)`; contraction `PB (Tz(c) - Tz(c')) (0.9 ‖c - c'‖_pr)` (pointwise 0.8865,
  weighted ≈ 0.088); self-map of the box; iterates `u k`, telescoping `PB (u(k+m) - u k) (δ 0.9^k)`,
  coordinatewise limits (Cauchy via `cauchySeq_of_le_geometric`), `PB (c - u k) (δ 0.9^k)`,
  admissibility of the limit, then `|Tz(c) n - c n| ≤ 2δ 0.9^{k+1}` for all k.

## Interfaces used
`Dw_props`, `Dseq_bound` (Dop), `mass_bound`, `plant_small`, `change_bounds`, `z0_bounds`,
`IsCorrection` fields `supp`, `sub`, `rem`. No interface problems found.
