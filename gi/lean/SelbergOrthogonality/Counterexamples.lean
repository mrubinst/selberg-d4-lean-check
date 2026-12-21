module

public import SelbergOrthogonality.Factorization
public import SelbergOrthogonality.Large
public import SelbergOrthogonality.Bounded

@[expose] public section

/-! # The counterexamples and their primitive divisors -/

noncomputable section
open Real Filter
namespace Selberg

theorem Constructed.degree_eq {d : Mode} {a : Coeff} {q : ℝ} {hq : 0 < q}
    (h : Constructed d hq a) : degree a = 2*d.k :=
  (h.entire.hasDegree h.member.mult.map_one).eq.trans (arch_degree _ _)

theorem LargeExamples.members {a b : Coeff} (h : LargeExamples a b) :
    Member a ∧ Member b ∧ degree a = 101 ∧ degree b = 101 ∧ a ≠ 1 ∧ b ≠ 1 := by
  obtain ⟨_,_,_,ha,hb,_⟩ := h.common
  exact ⟨ha.member,hb.member,ha.degree_eq.trans (by norm_num [Mode.k]),
    hb.degree_eq.trans (by norm_num [Mode.k]),ha.ne_one,hb.ne_one⟩

theorem LargeExamples.pair {a b : Coeff} (h : LargeExamples a b) :
    ∃ P Q : Coeff, Simultaneous P Q :=
  AllFactorizations.exists_pair h.strong h.members.1.factors h.members.2.1.factors

theorem BoundedExample.degree_eq {a : Coeff} (h : BoundedExample a) : degree a = 25 := by
  obtain ⟨_,_,_,hc,_⟩ := h.data
  exact hc.degree_eq.trans (by norm_num [Mode.k])

theorem PrimeError.counterexamples (h : PrimeError) :
    ∃ a b : Coeff, LargeExamples a b ∧ Factors a ∧ Factors b ∧ AllFactorizations a b := by
  obtain ⟨a,b,he⟩ := h.large_examples
  exact ⟨a,b,he,he.members.1.factors,he.members.2.1.factors,he.strong⟩

theorem PrimeError.primitive_pair (h : PrimeError) :
    ∃ P Q : Coeff, Simultaneous P Q ∧ (∀ n : ℤ, ¬ DiagonalLaw P n) ∧
      (∀ n : ℤ, ¬ DiagonalLaw Q n) ∧ ¬ MixedLaw P Q := by
  obtain ⟨_,_,h⟩ := h.large_examples
  obtain ⟨P,Q,hp⟩ := h.pair
  exact ⟨P,Q,hp,hp.left.not_diagonal,hp.right.not_diagonal,hp.left.not_mixed⟩

theorem PrimeError.refutes (h : PrimeError) :
    ¬ IntegerMainTerm ∧ ¬ UnitMainTerm ∧ ¬ Orthogonality := by
  obtain ⟨_,_,h⟩ := h.large_examples
  obtain ⟨_,_,hp⟩ := h.pair
  exact ⟨h.no_integer,hp.left.refutes.2⟩

theorem PrimeError.nonnegative (h : PrimeError) {r : ℝ} (hr : 0 ≤ r) :
    ∃ a : Coeff, Member a ∧ degree a = 101 ∧
      ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |diag a x - r * log (log x)| ≤ C := by
  obtain ⟨q,hq,a,_,ha,hf⟩ := h.arbitrary
  have hh := hf (√r) (√r)
  rw [Real.mul_self_sqrt hr] at hh
  obtain ⟨C,hC⟩ := hh
  refine ⟨a (√r),(ha _).member,(ha _).degree_eq.trans (by norm_num [Mode.k]),C,?_⟩
  filter_upwards [hC] with x hx
  rwa [corr_self,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hx

end Selberg
