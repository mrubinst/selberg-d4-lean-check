import SelbergChallenge.Statement

/-!
# Counterexamples to Selberg's orthogonality conjectures

For `F, G` in the Selberg class with Dirichlet coefficients `a_F(n)`, `a_G(n)`, consider the sum of
`a_F(p) conj(a_G(p)) / p` over the primes `p ≤ x`. Selberg conjectured that for every `F` the sum
for `F = G` is `n_F log log x + O(1)` with an integer `n_F`, that `n_F = 1` if `F` is primitive, and
that the sum for two distinct primitive functions is bounded. All three assertions are false.

This file states the main results. The `SelbergChallenge` library imports only Mathlib. The definitions
are in `SelbergChallenge/Statement.lean`, with the same text as `SelbergOrthogonality/Statement.lean`.

* `Selberg.large_sums`: Theorem 1.3.
* `Selberg.exists_primitive_factorization`: every function of the Selberg class is a finite product of
  primitive functions (the empty product is `1`).
* `Selberg.primitive_factors`: Theorem 1.4, for every two functions as in Theorem 1.3 and all their
  factorizations into primitive functions.
* `Selberg.prescribed_loglog`: Corollary 3.5.
* `Selberg.nonnegative_loglog`: every `α ≥ 0` is the coefficient of `log log x` in a diagonal sum with
  bounded remainder.
* `Selberg.small_abscissa`: Theorem A.1.
* `Selberg.not_diagonalConjecture`, `Selberg.not_primitiveDiagonalConjecture`: both parts of
  Conjecture 1.1 are false.
* `Selberg.not_mixedConjecture`: Conjecture 1.2 is false.
-/

open Real Filter Finset
namespace Selberg

/-- Theorem 1.3. There are two entire functions `F_+, F_-` of degree `101` in the Selberg class with
real coefficients and the same functional equation whose sums over primes are `ε δ W(x) + O(1)`. -/
theorem large_sums : ∃ F : ℤˣ → Coeff, LargeSums F := by
  sorry

/-- Every function of the Selberg class is a product of primitive functions. -/
theorem exists_primitive_factorization {a : Coeff} (ha : SelbergClass a) :
    ∃ (m : ℕ) (f : Fin m → Coeff), (∀ i, PrimitiveFunction (f i)) ∧ ∏ i, f i = a := by
  sorry

/-- Theorem 1.4. Factor `F_+` and `F_-` from Theorem 1.3 into primitive functions in any way. There
are distinct factors `P = U i` of `F_+` and `Q = V j` of `F_-` and a constant `c > 0` such that both
diagonal sums and the negative of the real part of the mixed sum are at least `c log x` for
infinitely many `x = 2^l`. -/
theorem primitive_factors {F : ℤˣ → Coeff} (hF : LargeSums F) {h k : ℕ}
    (U : Fin h → Coeff) (V : Fin k → Coeff)
    (hU : ∀ i, PrimitiveFunction (U i)) (hV : ∀ j, PrimitiveFunction (V j))
    (hUF : ∏ i, U i = F 1) (hVF : ∏ j, V j = F (-1)) :
    ∃ i j, U i ≠ V j ∧ ∃ c : ℝ, 0 < c ∧ ∃ᶠ l : ℕ in atTop,
      c * log (2 ^ l) ≤ min (diag (U i) (2 ^ l))
        (min (diag (V j) (2 ^ l)) (-(corr (U i) (V j) (2 ^ l)).re)) := by
  sorry

/-- Corollary 3.5. There is a family `(G_t)` of entire functions of degree `101` in the Selberg class,
all with the same functional equation, such that the sum for `G_t` and `G_v` is
`t v log log x + O(1)`. -/
theorem prescribed_loglog :
    ∃ (A : Archimedean) (G : ℝ → Coeff) (g : ℝ → ℂ → ℂ), A.degree = 101 ∧
      (∀ t, SelbergClass (G t) ∧ Continuation (G t) A 0 (g t)) ∧
      ∀ t v : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
        ‖corr (G t) (G v) x - ((t * v * log (log x) : ℝ) : ℂ)‖ ≤ C := by
  sorry

/-- Every `α ≥ 0` is the coefficient of `log log x` in the diagonal sum of an entire function of degree
`101` in the Selberg class, with bounded remainder. -/
theorem nonnegative_loglog {α : ℝ} (hα : 0 ≤ α) :
    ∃ (a : Coeff) (A : Archimedean) (g : ℂ → ℂ), SelbergClass a ∧ A.degree = 101 ∧
      Continuation a A 0 g ∧
      ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |diag a x - α * log (log x)| ≤ C := by
  sorry

/-- Theorem A.1. There is an entire function of degree `25` in the Selberg class with abscissa of
absolute convergence at most `3/5` and bounded diagonal sum. -/
theorem small_abscissa : ∃ a : Coeff, SmallAbscissa a := by
  sorry

/-- The first part of Conjecture 1.1 is false. -/
theorem not_diagonalConjecture : ¬ DiagonalConjecture := by
  sorry

/-- The second part of Conjecture 1.1 is false. -/
theorem not_primitiveDiagonalConjecture : ¬ PrimitiveDiagonalConjecture := by
  sorry

/-- Conjecture 1.2 is false. -/
theorem not_mixedConjecture : ¬ MixedConjecture := by
  sorry

end Selberg
