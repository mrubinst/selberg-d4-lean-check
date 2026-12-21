module

public import SelbergOrthogonality.PrimePairing
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Extraction of two distinct primitive factors on a common dyadic subsequence -/

noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace Selberg

theorem dyadic_top : Tendsto (fun j : ℕ => (2 : ℝ)^j) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt one_lt_two

theorem log_dominates_loglog {c : ℝ} (hc : 0 < c) (k : ℝ) :
    Tendsto (fun x : ℝ => c * Real.log x - k * Real.log (Real.log x)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_log_atTop.const_mul_atTop
    (show 0 < c / 2 by positivity))
  have h := (Real.isLittleO_log_id_atTop.const_mul_left k).def (half_pos hc)
  filter_upwards [Real.tendsto_log_atTop.eventually h, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 0)] with x hx hx'
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hx'] at hx
  change c / 2 * Real.log x ≤ c * Real.log x - k * Real.log (Real.log x)
  linarith [le_abs_self (k * Real.log (Real.log x))]

theorem diag_diverges {a : Coeff} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x : ℝ in atTop, c * Real.log x ≤ diag a x) (k : ℝ) :
    Tendsto (fun x => diag a x - k * Real.log (Real.log x)) atTop atTop :=
  tendsto_atTop_mono' atTop (h.mono fun _ hx => sub_le_sub_right hx _)
    (log_dominates_loglog hc k)

theorem not_diagonal_of_frequent {a : Coeff} {c : ℝ} (hc : 0 < c)
    (h : ∃ᶠ x : ℝ in atTop, c * Real.log x ≤ diag a x) (n : ℤ) :
    ¬ DiagonalLaw a n := by
  rintro ⟨C, hC⟩
  obtain ⟨x, h1, h2, h3⟩ :=
    (h.and_eventually (hC.and ((log_dominates_loglog hc n).eventually_gt_atTop C))).exists
  exact h3.not_ge ((sub_le_sub_right h1 _).trans (le_trans (le_abs_self _) h2))

theorem BadPair.not_diagonal {P Q : Coeff} (h : BadPair P Q) (n : ℤ) :
    ¬ DiagonalLaw P n := by
  obtain ⟨_, _, _, c, hc, h⟩ := h
  exact not_diagonal_of_frequent hc (dyadic_top.frequently (h.mono fun _ hj => hj.2)) n

theorem BadPair.not_mixed {P Q : Coeff} (h : BadPair P Q) : ¬ MixedLaw P Q := by
  obtain ⟨_, _, _, c, hc, h⟩ := h
  rintro ⟨C, hC⟩
  obtain ⟨j, hj, h₁, h₂⟩ := (h.and_eventually (dyadic_top.eventually
    (hC.and ((Real.tendsto_log_atTop.const_mul_atTop hc).eventually_gt_atTop C)))).exists
  have hn := (neg_le_abs (corr P Q (2^j)).re).trans (Complex.abs_re_le_norm _)
  change C < c * Real.log (2 ^ j) at h₂
  linarith [hj.1]

theorem BadPair.refutes {P Q : Coeff} (h : BadPair P Q) :
    ¬ IntegerMainTerm ∧ ¬ UnitMainTerm ∧ ¬ Orthogonality := by
  refine ⟨fun h' => ?_, fun h' => h.not_diagonal 1 (h' P h.1),
    fun h' => h.not_mixed (h' P Q h.1 h.2.1 h.2.2.1)⟩
  obtain ⟨n, hn⟩ := h' P h.1.1
  exact h.not_diagonal n hn

/-- For each finite sum, a negative upper bound is inherited by some
summand after division by the number of summands. -/
private theorem small_summand {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (b : ℝ) (hb : 0 < b) (h : ∑ i, f i ≤ -b) :
    ∃ i, f i ≤ -(b / (Fintype.card ι + 1 : ℝ)) := by
  let N : ℝ := Fintype.card ι
  have hn : 0 < N + 1 := by unfold N; positivity
  have hs : -b < ∑ _i : ι, -(b / (Fintype.card ι + 1 : ℝ)) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change -b < N * -(b / (N + 1))
    field_simp
    linarith
  by_contra! hn'
  exact (h.trans_lt hs).not_ge (sum_le_sum fun i _ => (hn' i).le)

theorem factors_corr {a b : Coeff} {m n : ℕ} (f : Fin m → Coeff) (g : Fin n → Coeff)
    (hf : ∀ i, Primitive (f i)) (hg : ∀ k, Primitive (g k))
    (hfa : ∏ i, f i = a) (hgb : ∏ k, g k = b)
    {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ j : ℕ in atTop, (corr a b (2 ^ j)).re ≤ -(A * Real.log (2 ^ j))) :
    ∃ i k, BadPair (f i) (g k) ∨ BadPair (g k) (f i) := by
  let c := A / (Fintype.card (Fin m × Fin n) + 1 : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hlog := dyadic_top.eventually (Real.tendsto_log_atTop.eventually_gt_atTop 0)
  have hh : ∀ᶠ j : ℕ in atTop, ∃ t : Fin m × Fin n,
      (corr (f t.1) (g t.2) (2^j)).re ≤ -(c * Real.log (2^j)) := by
    filter_upwards [h, hlog] with j hj hl
    rw [← hfa, ← hgb, corr_prod f g (fun i => (hf i).1.mult.map_one)
      (fun k => (hg k).1.mult.map_one), Complex.re_sum] at hj
    obtain ⟨t, ht⟩ := small_summand _ _ (mul_pos hA hl) hj
    exact ⟨t, by simpa [c, div_mul_eq_mul_div] using ht⟩
  obtain ⟨⟨i,k⟩, ht⟩ := frequently_exists.mp hh.frequently
  change ∃ᶠ j : ℕ in atTop, (corr (f i) (g k) (2^j)).re ≤ -(c * Real.log (2^j)) at ht
  have hne : f i ≠ g k := by
    intro he
    obtain ⟨j, hj, hl⟩ := (ht.and_eventually hlog).exists
    rw [he, corr_self, Complex.ofReal_re] at hj
    exact (diag_nonneg _ _).not_gt (hj.trans_lt (neg_neg_of_pos (mul_pos hc hl)))
  have hd := ht.mono fun j hj =>
    show ((corr (f i) (g k) (2^j)).re ≤ -(c * Real.log (2^j)) ∧
          c * Real.log (2^j) ≤ diag (f i) (2^j)) ∨
         ((corr (g k) (f i) (2^j)).re ≤ -(c * Real.log (2^j)) ∧
          c * Real.log (2^j) ≤ diag (g k) (2^j)) from by
      by_cases he : c * Real.log (2^j) ≤ diag (f i) (2^j)
      · exact Or.inl ⟨hj, he⟩
      · exact Or.inr ⟨by rwa [corr_swap, Complex.conj_re],
          by linarith [corr_lower (f i) (g k) (2^j)]⟩
  refine ⟨i, k, ?_⟩
  rcases frequently_or_distrib.mp hd with h'|h'
  · exact Or.inl ⟨hf i, hg k, hne, c, hc, h'⟩
  · exact Or.inr ⟨hg k, hf i, hne.symm, c, hc, h'⟩

theorem extract_pair {a b : Coeff} (ha : Factors a) (hb : Factors b)
    {A : ℝ} (hA : 0 < A)
    (h : ∀ᶠ x : ℝ in atTop, (corr a b x).re ≤ -(A * Real.log x)) :
    ∃ P Q, BadPair P Q := by
  obtain ⟨m, f, hf, hfa⟩ := ha
  obtain ⟨n, g, hg, hgb⟩ := hb
  obtain ⟨i, k, h' | h'⟩ :=
    factors_corr f g hf hg hfa hgb hA (dyadic_top.eventually h)
  · exact ⟨_, _, h'⟩
  · exact ⟨_, _, h'⟩

end Selberg
