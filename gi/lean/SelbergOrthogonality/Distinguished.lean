module

public import SelbergOrthogonality.Products
public import SelbergOrthogonality.ExplicitExamples

@[expose] public section

/-! # The specified factors and a common increasing subsequence -/

noncomputable section
open Real Filter
namespace Selberg.Selection

variable {a b : Coeff} (h : PairData a b)

/-- The indices are chosen in the retained rectangle. The three limits
are taken along the very same strictly increasing sequence of exponents. -/
def CommonSequence (p q : Coeff) : Prop :=
  ∃ k : ℕ → ℕ, StrictMono k ∧
    (∀ n, IsLeast (minimizers (U h) (V h) (2^(k n))) (indexPair h) ∧
      LargeAt p q (2^(k n))) ∧
    Tendsto (fun n => diag p (2^(k n))) atTop atTop ∧
    Tendsto (fun n => diag q (2^(k n))) atTop atTop ∧
    Tendsto (fun n => (corr p q (2^(k n))).re) atTop atBot

theorem chosen_subsequence : CommonSequence h (P h) (Q h) := by
  obtain ⟨k,hk,hk'⟩ := extraction_of_frequently_atTop (chosen_cutoffs h)
  have ht : Tendsto (fun n => pairConstant * log (2^(k n))) atTop atTop :=
    (tendsto_log_atTop.comp (dyadic_top.comp hk.tendsto_atTop)).const_mul_atTop pairConstant_pos
  exact ⟨k,hk,hk',tendsto_atTop_mono (fun n => (hk' n).2.2.1) ht,
    tendsto_atTop_mono (fun n => (hk' n).2.2.2) ht,
    tendsto_atBot_mono (fun n => (hk' n).2.1) (tendsto_neg_atTop_atBot.comp ht)⟩

structure Distinguished (p q : Coeff) : Prop where
  rule : Specifies h p q
  primitive : PrimitiveFunction p ∧ PrimitiveFunction q
  different : p ≠ q
  left : ∃ r, SelbergClass r ∧ p*r = a
  right : ∃ r, SelbergClass r ∧ q*r = b
  left_diagonal : ∀ m : ℤ, ¬ DiagonalLaw p m
  right_diagonal : ∀ m : ℤ, ¬ DiagonalLaw q m
  mixed : ¬ MixedLaw p q
  sequence : CommonSequence h p q

theorem distinguished : Distinguished h (P h) (Q h) := by
  obtain ⟨hp,hq,hne,hp',hq',hm,_⟩ := specified_properties h
  exact ⟨(specifies_iff h _ _).mpr ⟨rfl,rfl⟩,⟨hp,hq⟩,hne,
    (U_decomp h).cofactor (ofLex (indexPair h)).1,
    (V_decomp h).cofactor (ofLex (indexPair h)).2,hp',hq',hm,chosen_subsequence h⟩

theorem distinguished_unique : ∃! z : Coeff × Coeff, Distinguished h z.1 z.2 :=
  ⟨(P h,Q h),distinguished h,fun _ hz =>
    (specified_unique h).unique hz.rule (distinguished h).rule⟩

end Selberg.Selection
