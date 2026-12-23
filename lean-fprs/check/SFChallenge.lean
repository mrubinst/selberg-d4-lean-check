import SelbergOrthogonality.Statement
import SFChallengeInputs
import SFChallengeFPRS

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

/-- `Q_{t,η}(X) = 1 - tX - ηtX^3 + ηX^4` (13.1). -/
noncomputable def Qpoly (t η : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C t * Polynomial.X - Polynomial.C (η * t) * Polynomial.X ^ 3
    + Polynomial.C η * Polynomial.X ^ 4

/-- The existence consequence of Theorem 1.5 (i)–(iii) of `selberg-d4.tex`, assuming the three
estimates in `ClassicalInputs` (one large `Y = 2^k`; one real zero; simplicity, the nonreal zeros and
non-automorphy (iv) are not part of it). There are real `c_p` with `|c_p| ≤ 1/4` and `c_2 = 0`, and an
entire function `F = ∑ a(n) n^{-s}` of degree `4` in the Selberg class with real coefficients, whose
Euler factors are `Q_{c_p,χ(p)}(p^{-s})^{-1}`, `χ = χ₋₄`, which satisfies the axioms of Farmer, Pitale,
Ryan and Schmidt with no poles, local polynomials `Q_{c_p,χ(p)}`, conductor `N = 2^{4k+8} = 256 Y^4`,
signature `(2, 1)`, `μ = (0, 1)`, `ν = 1/2`, sign `1` and central character `χ₋₄` (as a character mod
`N`), and which vanishes at a real point `σ ∈ (21/40, 23/40)`, off the critical line. -/
def MainStatement : Prop :=
  ClassicalInputs →
  ∃ (a : Selberg.Coeff) (A : Selberg.Archimedean) (g : ℂ → ℂ) (c : ℕ → ℝ) (k : ℕ)
    (χ : DirichletCharacter ℂ (2 ^ (4 * k + 8))),
    Selberg.SelbergClass a ∧ A.degree = 4 ∧ Selberg.Continuation a A 0 g ∧
    (∀ n, (a n).im = 0) ∧ c 2 = 0 ∧
    (∀ p : ℕ, p.Prime → |c p| ≤ 1 / 4 ∧ ∀ x : ℂ, ‖x‖ < 1 →
      HasSum (fun j : ℕ => a (p ^ j) * x ^ j)
        ((Qpoly (c p) (ZMod.χ₄ (p : ZMod 4) : ℂ)).eval x)⁻¹) ∧
    a ≠ 1 ∧
    (∀ n : ℕ, χ (n : ZMod (2 ^ (4 * k + 8))) = (ZMod.χ₄ (n : ZMod 4) : ℂ)) ∧
    FPRS.SatisfiesWith a g
      { N := 2 ^ (4 * k + 8), hN := Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero),
        d₁ := 2, d₂ := 1, μ := ![0, 1], ν := ![1 / 2], ε := 1, χ := χ,
        F := fun p => Qpoly (c p) (ZMod.χ₄ (p : ZMod 4) : ℂ) } ∅ ∧
    ∃ σ : ℝ, 21 / 40 < σ ∧ σ < 23 / 40 ∧ g σ = 0

/-- To be proved. -/
theorem main : MainStatement := by
  sorry

end SF
