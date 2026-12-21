import SelbergOrthogonality.MainTheorems
import SelbergOrthogonality.PairTheorems
import SelbergOrthogonality.Determination
import SelbergOrthogonality.LogFamily
import SelbergOrthogonality.PrimeTheorem

/-!
# Counterexamples to Selberg's orthogonality conjectures

For `F, G` in the Selberg class with Dirichlet coefficients `a_F(n)`, `a_G(n)`, consider the sum of
`a_F(p) conj(a_G(p)) / p` over the primes `p ≤ x`. Selberg conjectured that for every `F` the sum
for `F = G` is `n_F log log x + O(1)` with an integer `n_F`, that `n_F = 1` if `F` is primitive, and
that the sum for two distinct primitive functions is bounded. All three assertions are false.

The definitions are in `SelbergOrthogonality/Statement.lean`.

* `Selberg.large_sums`, `Selberg.large_sums_at_scale`: Theorem 1.3.
* `Selberg.prescribed_primes`: Proposition 3.2.
* `Selberg.exists_primitive_factorization`: every function of the Selberg class is a finite product of
  primitive functions (the empty product is `1`).
* `Selberg.primitive_factors`: Theorem 1.4, for every two functions as in Theorem 1.3 and all their
  factorizations into primitive functions.
* `Selberg.chosen_primitive_pair` proves the final selection rule in Section 4 for any
  `LargeSums F`. The ordered factorizations and the recurring pair are both uniquely determined.
* `Selberg.distinguished_at_scale` includes both complementary factors and a common
  increasing subsequence for the three limits.
* `Selberg.determined_counterexample` specifies the least scale for the ordered
  quadrature, the two sign choices and their distinguished primitive factors.
* `Selberg.exact_large_sums` gives the opposite values at an infinite set of primes.
* `Selberg.large_abscissa` proves that both absolute convergence abscissae equal one.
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

/-- Theorem 1.3 with the prime values of Section 3 at every sufficiently large integer scale. -/
theorem large_sums_at_scale : ∀ᶠ L : ℕ in atTop, ∃ F : ℤˣ → Coeff, LargeScale.Examples L F :=
  LargeScale.examples prime_error

/-- At each sufficiently large integer scale the two prescribed sign choices
give a pair of functions with a uniquely specified pair of primitive factors. -/
theorem distinguished_at_scale :
    ∀ᶠ L : ℕ in atTop, ∃ F : ℤˣ → Coeff, ∃ e : LargeScale.Examples L F,
      ∃! z : Coeff × Coeff, Selection.Distinguished (Selection.data_of_sums e.sums) z.1 z.2 := by
  filter_upwards [large_sums_at_scale] with L ⟨F,e⟩
  exact ⟨F,e,Selection.distinguished_unique _⟩

/-- The least scale satisfying the mixed column bounds, the sign choices
from the two fixed points and the primitive pair are jointly unique. -/
theorem determined_counterexample :
    ∃! t : LargeScale.Data, LargeScale.Determines t ∧
      ∃ e : LargeScale.Examples t.1 t.2.1,
        Selection.Distinguished (Selection.data_of_sums e.sums) t.2.2.1 t.2.2.2 := by
  obtain ⟨t,ht,hu⟩ := LargeScale.determines_unique prime_error
  exact ⟨t,⟨ht,LargeScale.Determines.properties prime_error ht⟩,fun _ h => hu _ h.1⟩

/-- Lemma 3.1 for the primes whose rank in their dyadic interval is a multiple of the
thirty-ninth power of the interval index. -/
theorem sparse_primes :
    (∀ᶠ y : ℝ in atTop, ∀ H : ℝ, y^(7/10:ℝ) ≤ H → H ≤ y^(99/100:ℝ) →
      (((window y (y+H)).filter prescribedPrime).card : ℝ) ≤ 3*H/log y^40 ∧
      H/(8*log y) ≤ (((window y (y+H)).filter (fun p => ¬ prescribedPrime p)).card : ℝ) ∧
      (((window y (y+H)).filter (fun p => ¬ prescribedPrime p)).card : ℝ) ≤ 2*H/log y) ∧
    (Summable (fun p : ℕ => (if prescribedPrime p then log p ^ 34 else 0) / (p:ℝ))) ∧
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |weight {p | prescribedPrime p} x - W x| ≤ C :=
  ⟨prime_error.prescribed_interval,prescribed_moment,prime_error.prescribed_weight⟩

/-- Theorem 1.3. There are two entire functions `F_+, F_-` of degree `101` in the Selberg class with
real coefficients and the same functional equation whose sums over primes are `ε δ W(x) + O(1)`. -/
theorem large_sums : ∃ F : ℤˣ → Coeff, LargeSums F :=
  let ⟨_,F,hF⟩ := large_sums_at_scale.exists
  ⟨F,hF.sums⟩

/-- Every function of the Selberg class is a product of primitive functions. -/
theorem exists_primitive_factorization {a : Coeff} (ha : SelbergClass a) :
    ∃ (m : ℕ) (f : Fin m → Coeff), (∀ i, PrimitiveFunction (f i)) ∧ ∏ i, f i = a :=
  ha.factors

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
        (min (diag (V j) (2 ^ l)) (-(corr (U i) (V j) (2 ^ l)).re)) :=
  hF.primitive_factors U V hU hV hUF hVF

/-- At the selected primes of band j, prescribe t times j^(39/2) whenever
this is at most (log p)^20 in absolute value, and zero otherwise. -/
theorem loglog_at_scale : ∀ᶠ L : ℕ in atTop, ∃ G, LargeScale.LogFamily L G :=
  LargeScale.log_family prime_error

/-- Corollary 3.5. There is a family `(G_t)` of entire functions of degree `101` in the Selberg class,
all with the same functional equation, such that the sum for `G_t` and `G_v` is
`t v log log x + O(1)`. -/
theorem prescribed_loglog :
    ∃ (A : Archimedean) (G : ℝ → Coeff) (g : ℝ → ℂ → ℂ), A.degree = 101 ∧
      (∀ t, SelbergClass (G t) ∧ Continuation (G t) A 0 (g t)) ∧
      ∀ t v : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
        ‖corr (G t) (G v) x - ((t * v * log (log x) : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨L,G,hG⟩ := loglog_at_scale.exists
  obtain ⟨hq,hc⟩ := hG.constructed
  exact ⟨arch Mode.large.k_pos hq,G,fun t => continuation (G t) Mode.large.k (LargeScale.q L),
    by norm_num [Mode.k],fun t => ⟨(member_iff_selbergClass _).mp (hc t).member,(hc t).entire⟩,
    hG.pair⟩

/-- Every `α ≥ 0` is the coefficient of `log log x` in the diagonal sum of an entire function of degree
`101` in the Selberg class, with bounded remainder. -/
theorem nonnegative_loglog {α : ℝ} (hα : 0 ≤ α) :
    ∃ (a : Coeff) (A : Archimedean) (g : ℂ → ℂ), SelbergClass a ∧ A.degree = 101 ∧
      Continuation a A 0 g ∧
      ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |diag a x - α * log (log x)| ≤ C := by
  obtain ⟨A,G,g,hd,hG,hh⟩ := prescribed_loglog
  obtain ⟨C,hC⟩ := hh (√α) (√α)
  refine ⟨G (√α),A,g (√α),(hG _).1,hd,(hG _).2,C,hC.mono fun x hx => ?_⟩
  rwa [Real.mul_self_sqrt hα,corr_self,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hx

/-- Theorem A.1. There is an entire function of degree `25` in the Selberg class with abscissa of
absolute convergence at most `3/5` and bounded diagonal sum. -/
theorem small_abscissa : ∃ a : Coeff, SmallAbscissa a :=
  prime_error.smallAbscissa

/-- The first part of Conjecture 1.1 is false. -/
theorem not_diagonalConjecture : ¬ DiagonalConjecture :=
  fun h => prime_error.refutes.1 (diagonalConjecture_iff.mp h)

/-- The second part of Conjecture 1.1 is false. -/
theorem not_primitiveDiagonalConjecture : ¬ PrimitiveDiagonalConjecture :=
  fun h => prime_error.refutes.2.1 (primitiveDiagonalConjecture_iff.mp h)

/-- Conjecture 1.2 is false. -/
theorem not_mixedConjecture : ¬ MixedConjecture :=
  fun h => prime_error.refutes.2.2 (mixedConjecture_iff.mp h)

open LargeScale in
/-- Proposition 3.2, including the scale, the entire completion and the
one-based enumeration of primes in each dyadic interval. -/
theorem prescribed_primes :
    ∀ᶠ L : ℕ in atTop, ∀ α : ℕ → ℝ, Admissible L α →
      ∃ (a : Coeff) (g : ℂ → ℂ), SelbergClass a ∧ Differentiable ℂ g ∧
        AbsoluteProduct a g 1 ∧ Completed L g ∧
        (∀ n, (a n).im = 0) ∧ (Summable fun n : ℕ => ‖a n‖ / (n:ℝ)) ∧ Values L α a :=
  prime_error.prescribed_primes

/-- The exact local values, the obstruction to reciprocal polynomial factors,
and a constant valid for all primitive factorizations of the same functions. -/
theorem exact_large_sums :
    ∃ F : ℤˣ → Coeff, LargeSums F ∧ ExactProfile (F 1) (F (-1)) ∧
      (∀ ε, ¬ ReciprocalProduct (F ε)) ∧ UniformPair (F 1) (F (-1)) :=
  let ⟨_,F,hF⟩ := large_sums_at_scale.exists
  ⟨F,hF.sums,hF.exactValues,hF.noProduct,hF.uniform⟩

/-- The example in Appendix A forces a failure in every primitive factorization. -/
theorem small_failure :
    ∃ a : Coeff, SmallAbscissa a ∧ a ≠ 1 ∧ Factors a ∧ FactorFailure a :=
  prime_error.small_failure

end Selberg

#print axioms Selberg.sparse_primes
#print axioms Selberg.large_sums_at_scale
#print axioms Selberg.large_sums
#print axioms Selberg.exists_primitive_factorization
#print axioms Selberg.primitive_factors
#print axioms Selberg.Selection.canonical_unique
#print axioms Selberg.Selection.recurring_unique
#print axioms Selberg.Selection.specified_unique
#print axioms Selberg.Selection.chosen_cutoffs
#print axioms Selberg.chosen_primitive_pair
#print axioms Selberg.SelbergClass.mul
#print axioms Selberg.Selection.chosen_subsequence
#print axioms Selberg.distinguished_at_scale
#print axioms Selberg.determined_counterexample
#print axioms Selberg.Sampler.Ordered.unique
#print axioms Selberg.Sampler.fixed_unique
#print axioms Selberg.prescribed_primes
#print axioms Selberg.exact_large_sums
#print axioms Selberg.large_abscissa
#print axioms Selberg.small_failure
#print axioms Selberg.loglog_at_scale
#print axioms Selberg.prescribed_loglog
#print axioms Selberg.nonnegative_loglog
#print axioms Selberg.small_abscissa
#print axioms Selberg.not_diagonalConjecture
#print axioms Selberg.not_primitiveDiagonalConjecture
#print axioms Selberg.not_mixedConjecture
