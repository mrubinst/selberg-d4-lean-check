module

public import SelbergOrthogonality.Consequences

@[expose] public section

/-! # Two large diagonal sums and a negative mixed sum on the same subsequence -/

noncomputable section
open Filter Finset Real
open scoped ComplexConjugate
namespace Selberg

def Simultaneous (P Q : Coeff) : Prop :=
  Primitive P ∧ Primitive Q ∧ P ≠ Q ∧ ∃ c : ℝ, 0 < c ∧
    ∃ᶠ j : ℕ in atTop,
      (corr P Q (2 ^ j)).re ≤ -(c * log (2 ^ j)) ∧
        c * log (2 ^ j) ≤ diag P (2 ^ j) ∧ c * log (2 ^ j) ≤ diag Q (2 ^ j)

theorem Simultaneous.left {P Q : Coeff} (h : Simultaneous P Q) : BadPair P Q := by
  obtain ⟨hp,hq,hne,c,hc,h⟩ := h
  exact ⟨hp,hq,hne,c,hc,h.mono (fun _ hj => ⟨hj.1, hj.2.1⟩)⟩

theorem Simultaneous.right {P Q : Coeff} (h : Simultaneous P Q) : BadPair Q P := by
  obtain ⟨hp,hq,hne,c,hc,h⟩ := h
  refine ⟨hq,hp,hne.symm,c,hc,h.mono (fun _ hj => ⟨?_, hj.2.2⟩)⟩
  rw [corr_swap, Complex.conj_re]
  exact hj.1

theorem corr_young (a b : Coeff) (x L : ℝ) (hL : 0 < L) :
    2 * L * |(corr a b x).re| ≤ L^2 * diag a x + diag b x := by
  rw [corr_re, diag, diag, mul_sum, ← sum_add_distrib]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro p _
  rw [abs_div, Nat.abs_cast, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hn := Complex.abs_re_le_norm (a p * conj (b p))
  rw [norm_mul, RCLike.norm_conj] at hn
  exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * L)).trans
    (by linarith only [sq_nonneg (L * ‖a p‖ - ‖b p‖)])

theorem corr_prod_left {m : ℕ} (f : Fin m → Coeff)
    (hf : ∀ i, f i 1 = 1) (b : Coeff) (x : ℝ) :
    (corr (∏ i, f i) b x).re = ∑ i, (corr (f i) b x).re := by
  simp_rw [corr_re]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun p hp => ?_
  rw [prime_prod _ _ hf (mem_primesTo.mp hp).1, sum_mul, Complex.re_sum, sum_div]

theorem corr_prod_right {m : ℕ} (f : Fin m → Coeff)
    (hf : ∀ i, f i 1 = 1) (b : Coeff) (x : ℝ) :
    (corr b (∏ i, f i) x).re = ∑ i, (corr b (f i) x).re := by
  conv_lhs => rw [corr_swap, Complex.conj_re, corr_prod_left f hf]
  exact sum_congr rfl fun i _ => by rw [corr_swap,Complex.conj_re]

private theorem small_row {a b : Coeff} {x D A : ℝ} (hD : 0 < D)
    (ha : diag a x < A/(128*D^2)) (hb : diag b x ≤ 2*A) :
    -(corr a b x).re ≤ A/(8*D) := by
  have h := corr_young a b x (16*D) (by positivity)
  have h' : (16*D)^2 * diag a x ≤ 2*A := by
    apply le_trans (mul_le_mul_of_nonneg_left ha.le (sq_nonneg _))
    exact le_of_eq (by field_simp; ring)
  rw [le_div_iff₀ (by positivity)]
  linarith only [h,h',hb,mul_le_mul_of_nonneg_left (neg_le_abs (corr a b x).re) hD.le]

private theorem sum_rows {m n : ℕ} (f : Fin m → Coeff) (g : Fin n → Coeff)
    (hg : ∀ j, g j 1 = 1) {x D A : ℝ} (hD : 0 < D)
    (hb : diag (∏ j, g j) x ≤ 2*A) (hA : 0 < A) (hm : m ≤ D) :
    (∑ i, ∑ j, if diag (f i) x < A/(128*D^2) then -(corr (f i) (g j) x).re else 0)
      ≤ A/8 := by
  calc
    _ ≤ ∑ _i : Fin m, A/(8*D) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : diag (f i) x < A/(128*D^2)
      · simp only [ite_eq_left hi, sum_neg_distrib, ← corr_prod_right _ hg]
        exact small_row hD hi hb
      · simp only [ite_eq_right hi, sum_const_zero]
        positivity
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
      exact le_of_eq (by field_simp)

theorem select_indices {m n : ℕ} (f : Fin m → Coeff) (g : Fin n → Coeff)
    (hf : ∀ i, f i 1 = 1) (hg : ∀ j, g j 1 = 1)
    {x D A : ℝ} (hD : 0 < D) (hA : 0 < A) (hm : m ≤ D) (hn : n ≤ D)
    (ha : diag (∏ i, f i) x ≤ 2*A) (hb : diag (∏ j, g j) x ≤ 2*A)
    (hc : (corr (∏ i, f i) (∏ j, g j) x).re ≤ -(A/2)) :
    ∃ i j, (corr (f i) (g j) x).re ≤ -(A/(128*D^2)) ∧
      A/(128*D^2) ≤ diag (f i) x ∧ A/(128*D^2) ≤ diag (g j) x := by
  let t := A/(128*D^2)
  have ht : 0 < t := by unfold t; positivity
  have hr := sum_rows f g hg hD hb hA hm
  have hs := sum_rows g f hf hD ha hA hn
  rw [sum_comm] at hs
  have hconst : (∑ _i : Fin m, ∑ _j : Fin n, 2*t) ≤ A / 64 := by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_trans (show (m:ℝ) * (n*(2*t)) ≤ D * (D*(2*t)) by gcongr)
    exact le_of_eq (by unfold t; field_simp; ring)
  by_contra! h
  have hsum : -(corr (∏ i, f i) (∏ j, g j) x).re ≤ A/64 + A/8 + A/8 := by
    apply le_trans _ (add_le_add (add_le_add hconst hr) hs)
    rw [corr_prod_left f hf, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [corr_prod_right g hg, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [corr_swap (f i) (g j), Complex.conj_re]
    change -(corr (f i) (g j) x).re ≤ 2*t +
      (if diag (f i) x < t then -(corr (f i) (g j) x).re else 0) +
      (if diag (g j) x < t then -(corr (f i) (g j) x).re else 0)
    split
    next hi =>
      split
      next hj =>
        have hh := corr_young (f i) (g j) x 1 one_pos
        linarith only [hi,hj,hh,ht,le_abs_self (corr (f i) (g j) x).re]
      next => linarith
    next hi =>
      split
      next => linarith
      next hj =>
        have hh : -t < (corr (f i) (g j) x).re := by
          by_contra! he
          exact not_lt_of_ge (le_of_not_gt hj) (h i j he (le_of_not_gt hi))
        linarith
  linarith only [hsum,hc,hA]

/-- Quantification over both factorizations includes repeated factors. -/
def AllFactorizations (a b : Coeff) : Prop :=
  ∀ {m n : ℕ} (f : Fin m → Coeff) (g : Fin n → Coeff),
    (∀ i, Primitive (f i)) → (∀ j, Primitive (g j)) →
    ∏ i, f i = a → ∏ j, g j = b → ∃ i j, Simultaneous (f i) (g j)

theorem all_factorizations {a b : Coeff} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x : ℝ in atTop, diag a x ≤ 2 * (c * log x) ∧
      diag b x ≤ 2 * (c * log x) ∧ (corr a b x).re ≤ -((c * log x)/2)) :
    AllFactorizations a b := by
  intro m n f g hf hg hfa hgb
  subst a b
  let D : ℝ := (m:ℝ)+n+1
  have hD : 0 < D := by unfold D; positivity
  have hm : (m:ℝ) ≤ D := by unfold D; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hn : (n:ℝ) ≤ D := by unfold D; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  let r := c/(128*D^2)
  have hr : 0 < r := by unfold r; positivity
  have hlog := dyadic_top.eventually (tendsto_log_atTop.eventually_gt_atTop 0)
  have hh : ∀ᶠ k : ℕ in atTop, ∃ z : Fin m × Fin n,
      (corr (f z.1) (g z.2) (2^k)).re ≤ -(r * log (2^k)) ∧
        r * log (2^k) ≤ diag (f z.1) (2^k) ∧ r * log (2^k) ≤ diag (g z.2) (2^k) := by
    filter_upwards [dyadic_top.eventually h,hlog] with k hk hl
    obtain ⟨i,j,hij⟩ := select_indices f g (fun i => (hf i).1.mult.map_one)
      (fun j => (hg j).1.mult.map_one) hD (mul_pos hc hl) hm hn hk.1 hk.2.1 hk.2.2
    exact ⟨(i,j), by simpa only [r,div_mul_eq_mul_div] using hij⟩
  obtain ⟨⟨i,j⟩,hz⟩ := frequently_exists.mp hh.frequently
  refine ⟨i,j,hf i,hg j,?_,r,hr,hz⟩
  intro he
  obtain ⟨k,hk,hl⟩ := (hz.and_eventually hlog).exists
  have h' : (corr (f i) (g j) (2^k)).re ≤ -(r * log (2^k)) := hk.1
  rw [he, corr_self, Complex.ofReal_re] at h'
  exact (diag_nonneg _ _).not_gt (h'.trans_lt (neg_neg_of_pos (mul_pos hr hl)))

theorem AllFactorizations.exists_pair {a b : Coeff} (h : AllFactorizations a b)
    (ha : Factors a) (hb : Factors b) : ∃ P Q, Simultaneous P Q := by
  obtain ⟨_,f,hf,hfa⟩ := ha
  obtain ⟨_,g,hg,hgb⟩ := hb
  obtain ⟨i,j,hij⟩ := h f g hf hg hfa hgb
  exact ⟨_,_,hij⟩

end Selberg
