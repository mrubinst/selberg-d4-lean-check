# Kernel module notes (Lemmas 5.1, 5.2)

Status (20 Dec 2026): **done**. `SelbergD4.Kernel` builds on cpu162 with no `sorry` in the module.
`#print axioms` on `SD4.kernel_bound`, `Lx_measurable` and `Lx_continuousOn` lists
`propext, sorryAx, Classical.choice, Quot.sound`. The `sorryAx` comes only from the black-box
interfaces of other modules (Bessel, Dop, Exceptional, Primes); no Kernel file triggers a
"declaration uses sorry" warning.

Interfaces used: `Jb_contDiff`, `Jb_decay`, `Jb_abs_le_one` (Bessel); `Dw_props`, `taylor_D`,
`Dw_measurable`, `ordinary_measurable` (Dop); `exceptional` (Exceptional). No interface problem.

## Files
- `SelbergD4/Kernel.lean`: the interface theorems and the bookkeeping for Lemma 5.2. Atoms are
  handled by bounding partial sums (`summable_of_sum_range_le`); densities by a pointwise
  majorant plus `Integrable.mono'`.
- `Kernel/Regularity.lean`: `Lx_measurable'` writes D_x J_y as `F((x,y), N(x))`, where
  `N(x) = ⌊x+101h⌋₊` is measurable, and uses `measurable_from_prod_countable_left`.
  `Lx_continuous`: L_x is continuous in `y` on all of ℝ.
- `Kernel/Pointwise.lean`: defines `psiY Y y u = 2π(uy)^{1/4}/Y`, `etaK` (η = h/x, or 1 for x<Y),
  and the derivatives `phi1`, `phi2` of (5.6). `pointwise_bound` gives
  `v ≤ 1/η → |L| ≤ K₁ Y^{-2} η^{3/2}` (taylor_D with M = 3C_J(3/η)^{1/2}/(16x²)), and
  `|L| ≤ K₂ Y^{-2} v^{-3/2}` for every `y`.
- `Kernel/Lstar.lean`: `profile` splits the integral at y₀ = (c₀η)^{-4}, c₀ = 2πx^{1/4}/Y.
  `lstar_bound`: `‖L_x‖_* ≤ K Y^{-2} η^{3/2} (c₀η)^{-1/125}`, which is (5.5).
- `Kernel/Weight.lean`: `lstar_weight` gives
  `‖L_x‖_* ≤ K Y^{-249/250} x^{-κ} + [x ≥ Y, x exceptional] K Y^{-249/125} x^{-18327/25000}`.
  `Lstar_measurable`: the integral part by `StronglyMeasurable.integral_prod_right'`; the sup part
  equals the sup over positive rationals (by continuity), then `Measurable.iSup`.
- `Kernel/Dyadic.lean`: `dyadic_sum` and `dyadic_integral` (blocks [2^iY, 2^{i+1}Y], geometric series).

## Exponents
- Atoms: |z_n| ≤ S n^{1/500}, so the exceptional terms are ≤ S n^{-18277/25000}. Count exponent
  341/500.
- Densities: |f(x)| ≤ S x^{-1/500}, so the exceptional integrand is ≤ S x^{-18377/25000}.
- C = K (1 + CE D₁ + CE D₂) with D_j = 1/(1 - 2^{341/500 - a_j}). It does not depend on Y.

Note: `y^{-κ}`-weighted bounds give a slack factor Y^{-0.996} at ordinary/exceptional x ≥ Y
(Y^{-1.992} ≤ Y^{-0.996}); the sharp exponent 0.996 is needed only for 0 < x < Y.

Build: each file takes 9–15 s on cpu162; the whole module about 1 min.
A scratch file `SelbergD4/Kernel/Scratch.lean` (only `#print axioms`) was left in
ws/a_Kernel on cpu162. It is not imported, and it has been deleted locally.
