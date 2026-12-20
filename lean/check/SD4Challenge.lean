import Mathlib
import SelbergOrthogonality.Statement

/-! Challenge for the comparator, written by the checker from the frozen
`SelbergD4/Inputs.lean` and `SelbergD4/Statement.lean` (bodies verbatim). -/

/-!
# The three classical estimates taken as hypotheses

Numbering follows `selberg-d4.tex` (Section 2). These are published theorems that are not
formalized here. The main theorem `SD4.main` assumes them, in the forms below, which are
*weaker* than the published statements:

* `SelbergMeanSquare`: Selberg's mean square on the Riemann hypothesis, display (2.2), in the uniform
  proportional form: on RH, Saffari–Vaughan (1977), Lemma 5, (6.4) and the proof on p. 22 for `Ψ`
  defined by (6.6), give `∫_Z^{2Z} |ψ(u+ϖu) - ψ(u) - ϖu|² du ≪ ϖ Z² log²(2/ϖ)`; for `1/Z ≤ ϖ ≤ 1`
  and `Z ≥ 2`, `log(2/ϖ) ≤ 2 log Z` (enlarge the constant for bounded `Z`).
  The hypothesis is stated as an implication from `RiemannHypothesis`, as in the literature;
  inside the proof RH is supplied by the Lean proof in `lsernau/grh-lean`.
* `BrunTitchmarsh`: display (2.3). Montgomery–Vaughan (1973) prove
  `π(u+y) - π(u) < 2y/log y` for all `u > 0`, `y > 1`; we assume only `≤ (2+ε) y / log y` for
  `y ≥ y₀(ε)`, which already follows from Selberg's sieve.
* `ShiuBound`: display (2.4), Shiu (1980), Theorem 1, with modulus `k = 1`, for nonnegative
  multiplicative `g` with `g(n) ≤ 4^{ω(n)} τ₈(n)` (so `g(p^l) ≤ 32^l` and `g(n) ≪_ε n^ε`), on
  intervals `(X - H, X]` with `X^{1/4} ≤ H ≤ X`; we assume it only for `X ≥ X₀`.

This file imports only Mathlib.
-/

noncomputable section
open Real

namespace SD4

/-- Chebyshev's function `ψ(x) = ∑_{n ≤ x} Λ(n)`. -/
def psi (x : ℝ) : ℝ := ∑ n ∈ Finset.Iic ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

/-- (2.2), Selberg's mean square on the Riemann hypothesis, in the proportional form:
uniformly for `Z ≥ 2` and `Z⁻¹ ≤ ϖ ≤ 1`,
`∫_Z^{2Z} |ψ(u + ϖu) - ψ(u) - ϖu|² du ≤ C ϖ Z² log² Z`. -/
def SelbergMeanSquare : Prop :=
  RiemannHypothesis → ∃ C : ℝ, ∀ Z : ℝ, 2 ≤ Z → ∀ ϖ : ℝ, Z⁻¹ ≤ ϖ → ϖ ≤ 1 →
    ∫ u in Z..(2 * Z), (psi (u + ϖ * u) - psi u - ϖ * u) ^ 2 ≤ C * ϖ * Z ^ 2 * (Real.log Z) ^ 2

/-- (2.3), the Brun–Titchmarsh inequality with constant `2 + ε` for long intervals: the number of
primes `p` with `u < p ≤ u + y` is at most `(2 + ε) y / log y` once `y ≥ y₀(ε)`. -/
def BrunTitchmarsh : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y₀ : ℝ, ∀ u y : ℝ, 1 ≤ u → y₀ ≤ y →
    (((Finset.Ioc ⌊u⌋₊ ⌊u + y⌋₊).filter Nat.Prime).card : ℝ) ≤ (2 + ε) * y / Real.log y

/-- `4^{ω(n)} τ₈(n) = ∏_{p^j ∥ n} 4 binom(j+7, 7)`. -/
def tau8w (n : ℕ) : ℝ := n.factorization.prod fun _ j => 4 * ((j + 7).choose 7 : ℝ)

/-- (2.4), Shiu's theorem for `k = 1`: for nonnegative multiplicative `g ≤ 4^ω τ₈`, and
`X ≥ X₀`, `X^{1/4} ≤ H ≤ X`,
`∑_{X-H < n ≤ X} g(n) ≤ C (H / log X) exp(∑_{q ≤ X} g(q)/q)` (`q` prime). -/
def ShiuBound : Prop :=
  ∃ C X₀ : ℝ, ∀ g : ℕ → ℝ, g 1 = 1 → (∀ m n : ℕ, m.Coprime n → g (m * n) = g m * g n) →
    (∀ n, 0 ≤ g n) → (∀ n, 0 < n → g n ≤ tau8w n) →
    ∀ X H : ℝ, X₀ ≤ X → X ^ ((1 : ℝ) / 4) ≤ H → H ≤ X →
      ∑ n ∈ Finset.Ioc ⌊X - H⌋₊ ⌊X⌋₊, g n ≤
        C * H / Real.log X * Real.exp (∑ q ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, g q / q)

/-- The three classical inputs of Section 2. -/
def ClassicalInputs : Prop := SelbergMeanSquare ∧ BrunTitchmarsh ∧ ShiuBound

end SD4


/-!
# The statement proved: the Riemann hypothesis fails in the Selberg class (degree 4)

This file imports only Mathlib, Gu–Iskander's definitions of the Selberg class
(`SelbergOrthogonality/Statement.lean`: (S1)–(S5), the gamma data, the functional equation,
the diagonal sums of Selberg's Conjecture A), and `SelbergD4/Inputs.lean` (the three classical
estimates assumed, each stated there).
-/

namespace SD4

/-- The existence consequence of Theorem 1.2 (i)–(iv) of `selberg-d4.tex`, assuming the three estimates in
`ClassicalInputs` (one large `Y`; one real zero; simplicity and the nonreal zeros are not part of it).
There is an entire function `F` of degree `4` in the Selberg class, with real coefficients, whose
Euler factors are `P_t(p^{-s})^{-1}` with `P_t(X) = 1 - tX + tX^3 - X^4` and `|t| ≤ 1/4`, for
which `∑_{p ≤ x} |a(p)|²/p` stays bounded (so the diagonal coefficient is zero for a nonidentity member,
contrary to the positivity clause in Murty's formulation of Conjecture A), and
which vanishes at a real point `σ ∈ (21/40, 23/40)`, off the critical line. -/
def MainStatement : Prop :=
  ClassicalInputs →
  ∃ (a : Selberg.Coeff) (A : Selberg.Archimedean) (g : ℂ → ℂ),
    Selberg.SelbergClass a ∧ A.degree = 4 ∧ Selberg.Continuation a A 0 g ∧
    (∀ n, (a n).im = 0) ∧
    (∀ p : ℕ, p.Prime → ∃ t : ℝ, |t| ≤ 1 / 4 ∧ ∀ x : ℂ, ‖x‖ < 1 →
      HasSum (fun k : ℕ => a (p ^ k) * x ^ k) (1 - (t : ℂ) * x + (t : ℂ) * x ^ 3 - x ^ 4)⁻¹) ∧
    Selberg.DiagonalLaw a 0 ∧ a ≠ 1 ∧
    ∃ σ : ℝ, 21 / 40 < σ ∧ σ < 23 / 40 ∧ g σ = 0

/-- Theorem 1.2 (i)–(iv), assuming (2.2)–(2.4). To be proved. -/
theorem main : MainStatement := by
  sorry

end SD4
