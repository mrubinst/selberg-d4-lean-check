module

public import SelbergOrthogonality.UniformPair

@[expose] public section

/-! # The rectangle of retained indices in the primitive pairing argument -/

noncomputable section
open Real Filter Finset
namespace Selberg.Selection

variable {a b : Coeff} {m n : ℕ} {f : Fin m → Coeff} {g : Fin n → Coeff} {x : ℝ}

/-- Squaring the condition on the norms avoids taking square roots. -/
def retained (f : Fin m → Coeff) (x : ℝ) (i : Fin m) :=
  diag (∏ l, f l) x ≤ 64 * (m:ℝ)^2 * diag (f i) x

open scoped Classical

theorem discarded (ha : diag (∏ l, f l) x ≤ 5*W x/4)
    {i : Fin m} (hi : ¬ retained f x i) : (m:ℝ)^2 * diag (f i) x ≤ 5*W x/256 := by
  unfold retained at hi
  linarith

theorem removed_rows (hm : 0 < (m:ℝ)) (hg : ∀ j, g j 1 = 1)
    (ha : diag (∏ i, f i) x ≤ 5*W x/4) (hb : diag (∏ j, g j) x ≤ 5*W x/4)
    (hx : 0 < W x) :
    (∑ i, ∑ j, if retained f x i then 0 else -(corr (f i) (g j) x).re) ≤ 5*W x/32 := by
  calc
    _ ≤ ∑ _i : Fin m, 5*W x/(32*m) := by
      apply sum_le_sum
      intro i _
      by_cases hi : retained f x i
      · simp only [ite_eq_left hi,sum_const_zero]; positivity
      simp only [ite_eq_right hi,sum_neg_distrib,← corr_prod_right _ hg]
      have h := corr_young (f i) (∏ j, g j) x (8*m) (by positivity)
      have hl := mul_le_mul_of_nonneg_left
        (neg_le_abs (corr (f i) (∏ j, g j) x).re) hm.le
      rw [le_div_iff₀ (by positivity)]
      linarith only [h,hl,hb,discarded ha hi]
    _ = 5*W x/32 := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

theorem removed_intersection (hm : 0 < (m:ℝ)) (hn : 0 < (n:ℝ))
    (ha : diag (∏ i, f i) x ≤ 5*W x/4) (hb : diag (∏ j, g j) x ≤ 5*W x/4)
    {i : Fin m} {j : Fin n} (hi : ¬ retained f x i) (hj : ¬ retained g x j) :
    (corr (f i) (g j) x).re ≤ 5*W x/(256*m*n) := by
  have hh := corr_young (f i) (g j) x ((m:ℝ)/n) (by positivity)
  field_simp at hh
  have hl := mul_le_mul_of_nonneg_left (le_abs_self (corr (f i) (g j) x).re)
    (mul_pos hm hn).le
  rw [le_div_iff₀ (by positivity)]
  linarith only [hh,hl,discarded ha hi,discarded hb hj]

theorem retained_pair (hm : 0 < (m:ℝ)) (hn : 0 < (n:ℝ))
    (hf : ∀ i, f i 1 = 1) (hg : ∀ j, g j 1 = 1)
    (ha : diag (∏ i, f i) x ≤ 5*W x/4) (hb : diag (∏ j, g j) x ≤ 5*W x/4)
    (hc : (corr (∏ i, f i) (∏ j, g j) x).re ≤ -(7*W x/8)) (hx : 0 < W x) :
    ∃ i j, retained f x i ∧ retained g x j ∧ (corr (f i) (g j) x).re ≤ -(W x/(2*m*n)) := by
  have hr := removed_rows hm hg ha hb hx
  have hs := removed_rows hn hf hb ha hx
  rw [sum_comm] at hs
  let t := W x/(2*m*n)
  have ht : 0 < t := by unfold t; positivity
  have hconst : (∑ _i : Fin m, ∑ _j : Fin n, t) ≤ W x/2 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by unfold t; field_simp)
  by_contra! h
  have hsum : -(corr (∏ i, f i) (∏ j, g j) x).re ≤ W x/2 + 5*W x/32 + 5*W x/32 := by
    apply le_trans _ (add_le_add (add_le_add hconst hr) hs)
    rw [corr_prod_left f hf,← sum_neg_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [corr_prod_right g hg,← sum_neg_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [corr_swap (f i) (g j),Complex.conj_re]
    by_cases hi : retained f x i <;> by_cases hj : retained g x j <;> simp only [hi,hj,↓reduceIte]
    · have he : -t < (corr (f i) (g j) x).re := h i j hi hj
      linarith
    · linarith
    · linarith
    have hi' := removed_intersection hm hn ha hb hi hj
    have ht' : 5*W x/(256*m*n) ≤ t := by
      unfold t
      field_simp
      linarith
    linarith
  linarith

theorem W_top : Tendsto W atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_log_atTop.const_mul_atTop leading_pos)
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1] with x hx
  exact le_add_of_nonneg_right (mul_nonneg secondary_pos.le (log_nonneg hx))

/-- Only the degrees, nonconstancy, and the three estimates enter the
selection. No special form of the gamma factors is needed. -/
structure PairData (a b : Coeff) : Prop where
  members : Member a ∧ Member b ∧ degree a = 101 ∧ degree b = 101 ∧ a ≠ 1 ∧ b ≠ 1
  positive : PairAsymptotic a a 1 W
  negative : PairAsymptotic b b 1 W
  cross : PairAsymptotic a b (-1) W

theorem W_precise (h : PairData a b) :
    ∀ᶠ x in atTop, diag a x ≤ 5*W x/4 ∧ diag b x ≤ 5*W x/4 ∧
      (corr a b x).re ≤ -(7*W x/8) := by
  obtain ⟨A,hA⟩ := h.positive.diagonal
  obtain ⟨B,hB⟩ := h.negative.diagonal
  obtain ⟨C,hC⟩ := h.cross
  filter_upwards [hA,hB,hC,W_top.eventually_ge_atTop (4*A),W_top.eventually_ge_atTop (4*B),
    W_top.eventually_ge_atTop (8*C)] with x ha hb hc h₁ h₂ h₃
  have hh := (Complex.re_le_norm _).trans hc
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  exact ⟨by linarith [(abs_le.mp ha).2],by linarith [(abs_le.mp hb).2],by linarith⟩

end Selberg.Selection
