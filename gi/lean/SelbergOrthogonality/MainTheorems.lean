module

public import SelbergOrthogonality.Counterexamples
public import SelbergOrthogonality.GlobalLog
public import SelbergOrthogonality.Abscissa

@[expose] public section

/-! # The main theorems in terms of the definitions of Statement.lean -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem primitiveFunction_iff {a : Coeff} : PrimitiveFunction a ↔ Primitive a :=
  (primitive_iff_selbergClass a).symm

theorem diagonalConjecture_iff : DiagonalConjecture ↔ IntegerMainTerm := by
  simp only [DiagonalConjecture,IntegerMainTerm,member_iff_selbergClass]

theorem primitiveDiagonalConjecture_iff : PrimitiveDiagonalConjecture ↔ UnitMainTerm := by
  simp only [PrimitiveDiagonalConjecture,UnitMainTerm,primitiveFunction_iff]

theorem mixedConjecture_iff : MixedConjecture ↔ Orthogonality := by
  simp only [MixedConjecture,Orthogonality,primitiveFunction_iff]

/-- The two functions indexed by their signs. -/
def signs (a b : Coeff) (ε : ℤˣ) : Coeff := if ε = 1 then a else b

theorem signs_one (a b : Coeff) : signs a b 1 = a := ite_eq_left rfl

theorem signs_neg (a b : Coeff) : signs a b (-1) = b := ite_eq_right (by decide)

theorem LargeExamples.largeSums {a b : Coeff} (h : LargeExamples a b) :
    LargeSums (signs a b) := by
  obtain ⟨q,hq,hd,ha,hb,hpa,hpb⟩ := h.common
  refine ⟨?_,?_,⟨arch Mode.large.k_pos hq,
    fun ε => continuation (signs a b ε) Mode.large.k q,hd,?_⟩,?_⟩
  · intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [signs_one]; exact (member_iff_selbergClass a).mp ha.member
    · rw [signs_neg]; exact (member_iff_selbergClass b).mp hb.member
  · intro ε n
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [signs_one]; exact Complex.conj_eq_iff_im.mp (ha.real n)
    · rw [signs_neg]; exact Complex.conj_eq_iff_im.mp (hb.real n)
  · intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [signs_one]; exact ⟨ha.entire,hpa⟩
    · simp only [signs_neg]; exact ⟨hb.entire,hpb⟩
  · intro ε δ
    have hh : PairAsymptotic (signs a b ε) (signs a b δ) (((ε * δ : ℤˣ) : ℤ) : ℝ) W := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
      · simpa [signs_one] using h.positive
      · simpa [signs_one,signs_neg] using h.cross
      · simpa [signs_one,signs_neg] using h.reverse
      · simpa [signs_neg] using h.negative
    obtain ⟨C,hC⟩ := hh
    refine ⟨C,hC.mono fun x hx => ?_⟩
    simpa only [Complex.ofReal_mul,Complex.ofReal_intCast] using hx

theorem PrimeError.largeSums (h : PrimeError) : ∃ F : ℤˣ → Coeff, LargeSums F := by
  obtain ⟨_,_,hab⟩ := h.large_examples
  exact ⟨_,hab.largeSums⟩

namespace LargeSums
variable {F : ℤˣ → Coeff}

theorem pair (hF : LargeSums F) (ε δ : ℤˣ) :
    PairAsymptotic (F ε) (F δ) (((ε * δ : ℤˣ) : ℤ) : ℝ) W := by
  obtain ⟨C,hC⟩ := hF.sums ε δ
  refine ⟨C,hC.mono fun x hx => ?_⟩
  simpa only [Complex.ofReal_mul,Complex.ofReal_intCast] using hx

theorem allFactorizations (hF : LargeSums F) : AllFactorizations (F 1) (F (-1)) := by
  have h₁ : PairAsymptotic (F 1) (F 1) 1 W := by simpa using hF.pair 1 1
  have h₂ : PairAsymptotic (F (-1)) (F (-1)) 1 W := by simpa using hF.pair (-1) (-1)
  have h₃ : PairAsymptotic (F 1) (F (-1)) (-1) W := by simpa using hF.pair 1 (-1)
  apply all_factorizations leading_pos
  filter_upwards [W_bound h₁,W_bound h₂,W_cross h₃] with x ha hb hc
  exact ⟨ha.2,hb.2,hc⟩

/-- Theorem 1.4 for any two functions as in Theorem 1.3. -/
theorem primitive_factors (hF : LargeSums F) {h k : ℕ}
    (U : Fin h → Coeff) (V : Fin k → Coeff)
    (hU : ∀ i, PrimitiveFunction (U i)) (hV : ∀ j, PrimitiveFunction (V j))
    (hUF : ∏ i, U i = F 1) (hVF : ∏ j, V j = F (-1)) :
    ∃ i j, U i ≠ V j ∧ ∃ c : ℝ, 0 < c ∧ ∃ᶠ l : ℕ in atTop,
      c * log (2 ^ l) ≤ min (diag (U i) (2 ^ l))
        (min (diag (V j) (2 ^ l)) (-(corr (U i) (V j) (2 ^ l)).re)) := by
  obtain ⟨i,j,_,_,hne,c,hc,hh⟩ := hF.allFactorizations U V
    (fun i => primitiveFunction_iff.mp (hU i)) (fun j => primitiveFunction_iff.mp (hV j)) hUF hVF
  exact ⟨i,j,hne,c,hc,hh.mono fun l hl =>
    le_min hl.2.1 (le_min hl.2.2 (le_neg_of_le_neg hl.1))⟩

end LargeSums

theorem SelbergClass.factors {a : Coeff} (ha : SelbergClass a) :
    ∃ (m : ℕ) (f : Fin m → Coeff), (∀ i, PrimitiveFunction (f i)) ∧ ∏ i, f i = a := by
  obtain ⟨m,f,hf,hfa⟩ := ((member_iff_selbergClass a).mpr ha).factors
  exact ⟨m,f,fun i => primitiveFunction_iff.mpr (hf i),hfa⟩

theorem PrimeError.prescribed_loglog (h : PrimeError) :
    ∃ (A : Archimedean) (G : ℝ → Coeff) (g : ℝ → ℂ → ℂ), A.degree = 101 ∧
      (∀ t, SelbergClass (G t) ∧ Continuation (G t) A 0 (g t)) ∧
      ∀ t v : ℝ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
        ‖corr (G t) (G v) x - ((t * v * log (log x) : ℝ) : ℂ)‖ ≤ C := by
  obtain ⟨q,hq,a,hd,ha,hh⟩ := h.arbitrary
  exact ⟨arch Mode.large.k_pos hq,a,fun t => continuation (a t) Mode.large.k q,hd,
    fun t => ⟨(member_iff_selbergClass _).mp (ha t).member,(ha t).entire⟩,hh⟩

theorem PrimeError.nonnegative_loglog (h : PrimeError) {α : ℝ} (hα : 0 ≤ α) :
    ∃ (a : Coeff) (A : Archimedean) (g : ℂ → ℂ), SelbergClass a ∧ A.degree = 101 ∧
      Continuation a A 0 g ∧
      ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |diag a x - α * log (log x)| ≤ C := by
  obtain ⟨A,G,g,hd,hG,hh⟩ := h.prescribed_loglog
  obtain ⟨C,hC⟩ := hh (√α) (√α)
  refine ⟨G (√α),A,g (√α),(hG _).1,hd,(hG _).2,C,hC.mono fun x hx => ?_⟩
  rwa [Real.mul_self_sqrt hα,corr_self,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at hx

theorem BoundedExample.smallAbscissa {a : Coeff} (h : BoundedExample a) : SmallAbscissa a := by
  obtain ⟨q,hq,hd,hc,hp⟩ := h.data
  exact {
    mem := (member_iff_selbergClass a).mp hc.member
    entire := ⟨arch Mode.small.k_pos hq,continuation a Mode.small.k q,hd,hc.entire,hp⟩
    real := fun n => Complex.conj_eq_iff_im.mp (hc.real n)
    bound := h.bound
    summable := by simpa only [Complex.ofReal_re] using (hp ((3/5:ℝ):ℂ) le_rfl).2.1
    prime_sum := h.prime_sum
    abscissa := h.abscissa
    diagonal := h.diagonal }

theorem PrimeError.smallAbscissa (h : PrimeError) : ∃ a : Coeff, SmallAbscissa a := by
  obtain ⟨a,ha⟩ := h.bounded
  exact ⟨a,ha.smallAbscissa⟩

end Selberg
