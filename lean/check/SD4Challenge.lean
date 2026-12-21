import SelbergOrthogonality.Statement
import SD4ChallengeInputs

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

/-- To be proved. -/
theorem main : MainStatement := by
  sorry

end SD4
