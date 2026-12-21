module

public import SelbergOrthogonality.Choice
public import SelbergOrthogonality.Reciprocal

@[expose] public section

/-! # The distinguished primitive factors and the absolute convergence statements -/

noncomputable section
open Real Filter
namespace Selberg
open Selection

/-- The lexicographically selected occurrence in the canonical ordered
factorizations of any pair of functions from Theorem 1.3. -/
theorem chosen_primitive_pair {F : ℤˣ → Coeff} (hF : LargeSums F) :
    let h := data_of_sums hF
    ∃! z : Coeff × Coeff, Specifies h z.1 z.2 ∧
      PrimitiveFunction z.1 ∧ PrimitiveFunction z.2 ∧ z.1 ≠ z.2 ∧
      (∀ n : ℤ, ¬ DiagonalLaw z.1 n) ∧ (∀ n : ℤ, ¬ DiagonalLaw z.2 n) ∧
      ¬ MixedLaw z.1 z.2 ∧
      ∃ᶠ k : ℕ in atTop, IsLeast (minimizers (Selection.U h) (V h) (2^k)) (indexPair h) ∧
        pairConstant * log (2^k) ≤ min (diag z.1 (2^k))
          (min (diag z.2 (2^k)) (-(corr z.1 z.2 (2^k)).re)) := by
  let h := data_of_sums hF
  have ht := (specifies_iff h _ _).mpr ⟨rfl,rfl⟩
  exact ⟨(P h,Q h),⟨ht,specified_properties h⟩,fun _ hu =>
    (specified_unique h).unique hu.1 ht⟩

/-- Absolute convergence on the boundary is compatible with abscissa one. -/
theorem large_abscissa {F : ℤˣ → Coeff} (hF : LargeSums F) (ε : ℤˣ) :
    LSeries.abscissaOfAbsConv (F ε) = 1 := by
  obtain ⟨A,g,_,hg⟩ := hF.entire
  have hu : LSeriesSummable (F ε) 1 := ((hg ε).2 1 (by simp)).1.LSeriesSummable
  have hs : Summable (LSeries.term (F ε) 1) := hu
  apply abscissa_of_W ((member_iff_selbergClass _).mpr (hF.mem ε))
  · simpa only [norm_term,Complex.one_re,rpow_one] using hs.norm
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hF.pair 1 1
  · simpa using hF.pair (-1) (-1)

/-- For the exact opposite values, neither function can be a finite product
of Dirichlet series with reciprocal polynomial factors outside finite sets. -/
theorem PrimeError.exact_large_sums (h : PrimeError) :
    ∃ F : ℤˣ → Coeff, LargeSums F ∧ ExactProfile (F 1) (F (-1)) ∧
      (∀ ε, ¬ ReciprocalProduct (F ε)) ∧ UniformPair (F 1) (F (-1)) := by
  obtain ⟨a,b,hab,he⟩ := h.exact_examples
  obtain ⟨ha,hb⟩ := hab.no_products he
  refine ⟨signs a b,hab.largeSums,?_,?_,?_⟩
  · rwa [signs_one,signs_neg]
  · intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [signs_one]
    · rwa [signs_neg]
  · rw [signs_one,signs_neg]
    exact hab.uniform

/-- Every factorization of the example from the appendix already violates
at least one of the two assertions for primitive elements. -/
theorem PrimeError.small_failure (h : PrimeError) :
    ∃ a : Coeff, SmallAbscissa a ∧ a ≠ 1 ∧ Factors a ∧ FactorFailure a := by
  obtain ⟨a,ha⟩ := h.bounded
  exact ⟨a,ha.smallAbscissa,ha.nontrivial,ha.factors,ha.failure⟩

end Selberg
