# Module FPRS — notes

Status (22 Dec 2026): **done**. `SF.fprs_of_theta` (statement unchanged) is proved, with no `sorry` in
the module. `lake build SelbergFPRS.FPRS` succeeds in ws/a_FPRS on cpu162, against the stub Euler.
`#print axioms SF.fprs_of_theta` = `[propext, sorryAx, Classical.choice, Quot.sound]`. The `sorryAx`
comes only from the Euler stub: a transitive scan of the proof's constants finds `sorryAx` used
directly only by `localPoly_factor`, `eulerCoeff_zero`, `eulerCoeff_one`, `eulerCoeff_mul`,
`eulerCoeff_prime_pow`, `localCoeff_one` and `selberg_of_theta`. Every auxiliary lemma of the module
has axioms `[propext, Classical.choice, Quot.sound]`.

## Files
- `SelbergFPRS/FPRS.lean`: the proof of `fprs_of_theta`, taking Axioms 1–5 in turn (§13.4).
- `SelbergFPRS/FPRS/Local.lean`: the facts about `Qpoly` (eval, coefficients 0/1/4, degree ≤ 4, and = 4
  when `η ≠ 0`, `Qpoly 0 0 = 1`); `χ₄` at primes; `eta_cast`; `prime_dvd_N`; `chiN k :=
  changeLevel (4 ∣ 2^{4k+8}) (χ₄ ∘ Int.cast)` with `chiN_apply` and `chiN_neg_one`; `euler_hasProd`
  (Mathlib's `EulerProduct.eulerProduct_hasProd` applied to `n ↦ a(n) n^{-s}`, together with
  `∑_p |E_p − 1| ≤ ∑_p ∑_{e≥1} |a(p^e)| p^{-eσ} ≤ ∑_n |a(n)| n^{-σ}`).
- `SelbergFPRS/FPRS/Gamma.lean`: (13.8). `const_eq` turns every power into an exponential and
  compares the exponents; `gammaFactor_eq`: `N^{s/2} Γ_ℝ(s) Γ_ℝ(s+1) Γ_ℂ(s+½) = 4√2 q^{-2s} Γ(2s)`
  for every `s`, from `Complex.Gamma_mul_Gamma_add_half` applied at `s/2` and at `s`.
- `SelbergFPRS/FPRS/Mellin.lean`: `theta_eq` and `theta_symmetry` (copied from d4's `Euler/Axioms.lean`),
  `ec_isMultiplicative` (from the same file), `theta_mellinConvergent` (Gu–Iskander's strong FE pair,
  rebuilt as in their `mellin_entire_reflect`), and `mellin_strip_bound`.

## The proof
`Λ(s) := 4√2 · mellin Θ (2s)`, where `Θ = Selberg.theta a 2 (π/Y)`. This is the paper's
`Λ_χ = 4√2 Λ`, and `F = gY = mellin Θ (2s) q^{2s} / Γ(2s)` (Gu–Iskander's `continuation`).
- Ax 1: `Continuation.series` from `selberg_of_theta`; `S = ∅`; `gY` is entire.
- Ax 2: `Λ = gammaFactor · F` wherever the gamma factors are regular, since regularity gives
  `Γ(2s) ≠ 0` (split by the parity of `m` in `2s = −m`). `Λ` is entire by `mellin_entire_reflect`.
  Strips: see departure 1 below. Sign 1: `Λ(1 − s̄) = 4√2 M(2 − 2s̄) = 4√2 M(2s̄) = 4√2 conj M(2s)`,
  using the reflection `M(2 − z) = M(z)` and `mellin_conj_real` (the coefficients are real).
- Ax 3: Euler product as above. The local sum is the third conjunct of `selberg_of_theta`, at
  `x = p^{-s}`. `F_p(0) = 1`. The degree is 4 at odd `p` (where `χ₄(p) = ±1`), and at `p = 2` it is
  `Qpoly 0 0 = 1`, of degree `0 < 4`, using `c_2 = 0` and `χ₄(2) = 0`.
- Ax 4: `μ = 0, 1` and `ν = 1/2 = 1/2·1`. At odd `p`, `localPoly_factor` gives the polynomial
  identity as functions, and `Polynomial.funext` turns it into an identity of polynomials. At
  `p = 2`, `α = ∅` and `m = ∅`.
- Ax 5: `coeff 1 = −c_p = −a(p)` (`eulerCoeff_prime_pow`, `localCoeff_one`). `coeff 4 = χ₄(p)`, which
  equals `(−1)^4 χ(p)` by `chiN_apply`. Balanced: the sum is real. Parity: `0 + 1 + (2·½ + 1) = 3`,
  and `χ(−1) = χ₄(−1) = −1`.

## Departures from the paper's proof
1. **Axiom 2a (vertical strips).** The paper writes `Λ(s) = ∫_1^∞ Θ(t)(t^{2s} + t^{2−2s}) dt/t` and
   bounds the integrand. The Lean uses instead the absolute convergence of `∫_0^∞ t^{2s−1} Θ(t) dt`
   for every `s`. That convergence comes from Mathlib's strong FE pair: `Θ` decays rapidly at `∞`,
   and at `0` through `Θ(1/t) = t² Θ(t)`, which is the content of the split. The Lean then bounds
   `t^{σ−1} ≤ t^{σ₁−1} + t^{σ₂−1}` for `σ₁ ≤ σ ≤ σ₂`. The argument is the same, but the integral
   is not split at `t = 1`. Reason: Gu–Iskander's library exports the strong-FE-pair route but no
   split formula.
2. **Axiom 1 (absolute convergence).** The paper deduces it from `|a(n)| ≤ τ_4(n)`. The Lean takes it
   from `Continuation.series` in `selberg_of_theta`, which rests on the Ramanujan bound (S4),
   itself proved from that divisor bound in Euler. This is the same fact, reached through the
   interface.

There are no other departures. The constant `4√2` and `N^{1/2} = 16B` enter exactly as in (13.8).

## Build
On cpu162: `Local` 9 s, `Gamma` 9 s, `Mellin` 11 s, `FPRS` 15 s (about 45 s in all, after the stub
Euler). Scratch checks: `ws/a_FPRS/scratch/{Ax,Sor}.lean` (`#print axioms`, and the scan for
direct `sorryAx` users).
