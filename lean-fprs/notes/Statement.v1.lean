import SelbergOrthogonality.Statement
import SelbergFPRS.Inputs
import SelbergFPRS.FPRSAxioms

/-!
# The statement proved: a function satisfying the axioms of Farmer, Pitale, Ryan and Schmidt,
# in the Selberg class of degree 4, with a zero off the critical line

This file imports only Mathlib, Gu–Iskander's definitions of the Selberg class
(`SelbergOrthogonality/Statement.lean`: (S1)–(S5), the gamma data, the functional equation),
`SelbergFPRS/Inputs.lean` (the three classical estimates assumed, each stated there) and
`SelbergFPRS/FPRSAxioms.lean` (the five FPRS axioms, each stated there).
-/

open scoped ComplexConjugate

namespace SF

/-- The existence consequence of Theorem 1.5 (i)–(iii) of `selberg-d4.tex`, assuming the three
estimates in `ClassicalInputs` (one large `Y = 2^k`; one real zero; simplicity, the nonreal zeros and
non-automorphy (iv) are not part of it). There is an entire function `F` of degree `4` in the Selberg
class, with real coefficients, whose Euler factors are `Q_{t,χ(p)}(p^{-s})^{-1}` with
`Q_{t,η}(X) = 1 - tX - ηtX^3 + ηX^4`, `χ = χ₋₄`, `|t| ≤ 1/4` and `t = 0` at `p = 2`, which satisfies
the axioms of Farmer, Pitale, Ryan and Schmidt with conductor `N = 2^{4k+8} = 256 Y^4`, signature
`(2, 1)`, `μ = (0, 1)`, `ν = 1/2`, sign `1` and central character `χ₋₄` (as a character mod `N`), and
which vanishes at a real point `σ ∈ (21/40, 23/40)`, off the critical line. -/
def MainStatement : Prop :=
  ClassicalInputs →
  ∃ (a : Selberg.Coeff) (A : Selberg.Archimedean) (g : ℂ → ℂ),
    Selberg.SelbergClass a ∧ A.degree = 4 ∧ Selberg.Continuation a A 0 g ∧
    (∀ n, (a n).im = 0) ∧
    (∀ p : ℕ, p.Prime → ∃ t : ℝ, |t| ≤ 1 / 4 ∧ (p = 2 → t = 0) ∧ ∀ x : ℂ, ‖x‖ < 1 →
      HasSum (fun k : ℕ => a (p ^ k) * x ^ k)
        (1 - (t : ℂ) * x - (ZMod.χ₄ (p : ZMod 4) : ℂ) * (t : ℂ) * x ^ 3
          + (ZMod.χ₄ (p : ZMod 4) : ℂ) * x ^ 4)⁻¹) ∧
    a ≠ 1 ∧
    (∃ (k : ℕ) (χ : DirichletCharacter ℂ (2 ^ (4 * k + 8))) (F : ℕ → Polynomial ℂ),
      (∀ n : ℕ, χ (n : ZMod (2 ^ (4 * k + 8))) = (ZMod.χ₄ (n : ZMod 4) : ℂ)) ∧
      FPRS.Satisfies a g
        { N := 2 ^ (4 * k + 8), hN := Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero),
          d₁ := 2, d₂ := 1, μ := ![0, 1], ν := ![1 / 2], ε := 1, χ := χ, F := F }) ∧
    ∃ σ : ℝ, 21 / 40 < σ ∧ σ < 23 / 40 ∧ g σ = 0

end SF
