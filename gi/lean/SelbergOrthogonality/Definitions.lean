module

public import SelbergOrthogonality.Statement

@[expose] public section

/-!
# The local form of the Euler axiom

The development works with the Euler axiom stated one prime at a time. GlobalLog.lean proves that
`Member` and `Primitive` agree with `SelbergClass` and `PrimitiveFunction`.
-/

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg

/-- The logarithm of the p-factor is a power series with zero constant
term, with the same exponent strictly below one half at every prime. -/
def Euler (a : Coeff) : Prop :=
  ∃ θ C : ℝ, θ < 1 / 2 ∧ 0 < C ∧ ∀ p : ℕ, p.Prime →
    ∃ b : ℕ → ℂ, b 1 = a p ∧
      (∀ j : ℕ, 0 < j → ‖b j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ)) ∧
      ∀ z : ℂ, ‖z‖ < (p : ℝ)⁻¹ →
        ∃ l : ℂ, HasSum (fun j : ℕ => b (j+1) * z ^ (j+1)) l ∧
          HasSum (fun j : ℕ => a (p ^ j) * z ^ j) (Complex.exp l)

/-- The Selberg class. Absolute convergence is included in LSeriesHasSum. -/
structure Member (a : Coeff) : Prop where
  mult : a.IsMultiplicative
  ramanujan : Ramanujan a
  euler : Euler a
  analytic : ∃ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g

def Primitive (a : Coeff) : Prop :=
  Member a ∧ a ≠ 1 ∧ ∀ b c : Coeff, Member b → Member c → a = b * c → b = 1 ∨ c = 1

def IntegerMainTerm : Prop := ∀ a : Coeff, Member a → ∃ n : ℤ, DiagonalLaw a n

def UnitMainTerm : Prop := ∀ a : Coeff, Primitive a → DiagonalLaw a 1

def Orthogonality : Prop :=
  ∀ a b : Coeff, Primitive a → Primitive b → a ≠ b → MixedLaw a b

/-- The common subsequence statement uses the actual dyadic cutoffs. -/
def BadPair (P Q : Coeff) : Prop :=
  Primitive P ∧ Primitive Q ∧ P ≠ Q ∧ ∃ c : ℝ, 0 < c ∧
    ∃ᶠ j : ℕ in atTop,
      (corr P Q (2 ^ j)).re ≤ -(c * Real.log (2 ^ j)) ∧
        c * Real.log (2 ^ j) ≤ diag P (2 ^ j)

end Selberg
