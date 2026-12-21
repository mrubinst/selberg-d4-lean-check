module

public import SelbergOrthogonality.Counterexamples

@[expose] public section

/-! # A common numerical constant for all primitive factorizations -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem hasDegree_one : HasDegree 1 0 := by
  refine ⟨0,fun _ => 1,differentiable_const _,fun s _ => ?_,0,?_⟩
  · simpa only [value,pow_zero,div_one] using unit_series s
  · refine Eventually.of_forall fun B => ⟨⟨1,one_pos,?_⟩,⟨1,one_pos,?_⟩⟩ <;> simp [value]

theorem hasDegree_finset {ι : Type*} (s : Finset ι) (f : ι → Coeff)
    (h : ∀ i, Member (f i)) :
    HasDegree (∏ i ∈ s, f i) (∑ i ∈ s, degree (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact hasDegree_one
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i).hasDegree.mul ih

theorem factor_count {m : ℕ} (f : Fin m → Coeff) (h : ∀ i, Primitive (f i)) :
    (m:ℝ) ≤ degree (∏ i, f i) := by
  rw [(hasDegree_finset univ f (fun i => (h i).1)).eq]
  simpa using (sum_le_sum (s := univ) (fun i _ => degree_gap _ (h i).1 (h i).2.1))

def pairConstant := leading / (128*101^2)

theorem pairConstant_pos : 0 < pairConstant := by
  unfold pairConstant
  have := leading_pos
  positivity

def UniformPair (a b : Coeff) : Prop :=
  ∀ {m n : ℕ} (f : Fin m → Coeff) (g : Fin n → Coeff),
    (∀ i, Primitive (f i)) → (∀ j, Primitive (g j)) →
    ∏ i, f i = a → ∏ j, g j = b →
    ∃ i j, f i ≠ g j ∧ ∃ᶠ k : ℕ in atTop,
      (corr (f i) (g j) (2^k)).re ≤ -(pairConstant * log (2^k)) ∧
      pairConstant * log (2^k) ≤ diag (f i) (2^k) ∧
      pairConstant * log (2^k) ≤ diag (g j) (2^k)

theorem LargeExamples.uniform {a b : Coeff} (h : LargeExamples a b) : UniformPair a b := by
  intro m n f g hf hg hfa hgb
  have hm := (factor_count f hf).trans_eq (congrArg degree hfa)
  have hn := (factor_count g hg).trans_eq (congrArg degree hgb)
  rw [h.members.2.2.1] at hm
  rw [h.members.2.2.2.1] at hn
  subst a b
  have hlog := dyadic_top.eventually (tendsto_log_atTop.eventually_gt_atTop 0)
  have hh : ∀ᶠ k : ℕ in atTop, ∃ z : Fin m × Fin n,
      (corr (f z.1) (g z.2) (2^k)).re ≤ -(pairConstant * log (2^k)) ∧
        pairConstant * log (2^k) ≤ diag (f z.1) (2^k) ∧
        pairConstant * log (2^k) ≤ diag (g z.2) (2^k) := by
    filter_upwards [dyadic_top.eventually (W_bound h.positive),
      dyadic_top.eventually (W_bound h.negative),dyadic_top.eventually (W_cross h.cross),
      hlog] with k ha hb hc hl
    obtain ⟨i,j,hij⟩ := select_indices f g (fun i => (hf i).1.mult.map_one)
      (fun j => (hg j).1.mult.map_one) (by norm_num : (0:ℝ)<101) (mul_pos leading_pos hl)
      hm hn ha.2 hb.2 hc
    exact ⟨(i,j),by simpa only [pairConstant,div_mul_eq_mul_div] using hij⟩
  obtain ⟨⟨i,j⟩,hz⟩ := frequently_exists.mp hh.frequently
  refine ⟨i,j,?_,hz⟩
  intro he
  obtain ⟨k,hk,hl⟩ := (hz.and_eventually hlog).exists
  have h' : (corr (f i) (g j) (2^k)).re ≤ -(pairConstant * log (2^k)) := hk.1
  rw [he,corr_self,Complex.ofReal_re] at h'
  exact (diag_nonneg _ _).not_gt (h'.trans_lt (neg_neg_of_pos (mul_pos pairConstant_pos hl)))

end Selberg
