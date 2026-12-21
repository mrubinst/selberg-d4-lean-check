module

public import SelbergOrthogonality.Counterexamples

@[expose] public section

/-! # Abscissae of absolute convergence and the degree 25 contradiction -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem BoundedExample.abscissa {a : Coeff} (h : BoundedExample a) :
    LSeries.abscissaOfAbsConv a ≤ ((3/5:ℝ) : EReal) := by
  obtain ⟨q,_,_,_,ha⟩ := h.data
  let s := ((3/5:ℝ):ℂ)
  have hs : LSeriesSummable a s := HasSum.summable (ha s le_rfl).1
  exact hs.abscissaOfAbsConv_le

theorem diag_bound_of_abscissa {a : Coeff} (ha : Member a)
    (h : LSeries.abscissaOfAbsConv a < 1) : ∃ M : ℝ, ∀ x, diag a x ≤ M := by
  obtain ⟨σ,hs,hs'⟩ := EReal.exists_between_coe_real h
  have hd : 0 < 1-σ := sub_pos.mpr (by exact_mod_cast hs')
  obtain ⟨C,hC⟩ := ha.ramanujan _ hd
  have hC' : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1)
  have ht : Summable (LSeries.term a σ) := LSeriesSummable_of_abscissaOfAbsConv_lt_re hs
  let f := fun n : ℕ => C * ‖a n‖ / (n:ℝ)^σ
  have hf : Summable f := by
    simpa only [f,mul_div_assoc,norm_term,Complex.ofReal_re] using ht.norm.mul_left C
  refine ⟨∑' n, f n,fun x => ?_⟩
  apply le_trans _ (hf.sum_le_tsum (primesTo x) (fun p _ => by unfold f; positivity))
  apply sum_le_sum
  intro p hp
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_primesTo.mp hp).1.pos
  calc
    ‖a p‖^2 / (p:ℝ) ≤ C * (p:ℝ)^(1-σ) * ‖a p‖ / p := by
      rw [sq]; gcongr; exact hC p
    _ = f p := by
      unfold f
      rw [rpow_sub hp',rpow_one]
      field_simp

theorem abscissa_of_W {a : Coeff} (ha : Member a) (hs : Summable fun n : ℕ => ‖a n‖ / (n:ℝ))
    (h : PairAsymptotic a a 1 W) : LSeries.abscissaOfAbsConv a = 1 := by
  have ht : LSeriesSummable a 1 := by
    apply Summable.of_norm
    simpa only [norm_term,Complex.one_re,rpow_one] using hs
  apply le_antisymm (by simpa using ht.abscissaOfAbsConv_le)
  by_contra! hn
  obtain ⟨M,hM⟩ := diag_bound_of_abscissa ha hn
  obtain ⟨x,hx,hx'⟩ := ((W_bound h).and
    ((tendsto_log_atTop.const_mul_atTop (half_pos leading_pos)).eventually_gt_atTop M)).exists
  exact hx'.not_ge (hx.1.trans (hM x))

theorem LargeExamples.abscissae {a b : Coeff} (h : LargeExamples a b) :
    LSeries.abscissaOfAbsConv a = 1 ∧ LSeries.abscissaOfAbsConv b = 1 := by
  obtain ⟨_,_,_,ha,hb,_⟩ := h.common
  exact ⟨abscissa_of_W ha.member ha.absSum h.positive,
    abscissa_of_W hb.member hb.absSum h.negative⟩

/-- The small example already forces a failure in every primitive
factorization, even without any degree 101 examples. -/
def FactorFailure (a : Coeff) : Prop :=
  ∀ {m : ℕ} (f : Fin m → Coeff), (∀ i, Primitive (f i)) → ∏ i, f i = a →
    (∃ i, ¬ DiagonalLaw (f i) 1) ∨
    (∃ i j, f i ≠ f j ∧ ¬ MixedLaw (f i) (f j))

theorem factor_failure_of_bounded {a : Coeff} (ha : a ≠ 1)
    {M : ℝ} (hM : ∀ x, diag a x ≤ M) : FactorFailure a := by
  intro m f hf he
  have hm : 0 < (m:ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! hh
    obtain rfl := Nat.eq_zero_of_le_zero hh
    exact ha (by simpa using he.symm)
  by_contra! h
  have lower (t : Fin m × Fin m) : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      (if t.1 = t.2 then log (log x) else 0) - C ≤ (corr (f t.1) (f t.2) x).re := by
    rcases t with ⟨i,j⟩
    dsimp
    by_cases hij : i = j
    · subst j
      obtain ⟨C,hC⟩ := h.1 i
      refine ⟨C,?_⟩
      filter_upwards [hC] with x hx
      rw [ite_eq_left rfl,corr_self,Complex.ofReal_re]
      norm_num only [Int.cast_one,one_mul] at hx
      linarith [(abs_le.mp hx).1]
    simp only [ite_eq_right hij]
    by_cases heq : f i = f j
    · exact ⟨0,Eventually.of_forall fun x => by
        rw [heq,corr_self,Complex.ofReal_re,sub_zero]; exact diag_nonneg _ _⟩
    obtain ⟨C,hC⟩ := h.2 i j heq
    refine ⟨C,?_⟩
    filter_upwards [hC] with x hx
    rw [zero_sub]
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hx)).1
  choose C hC using lower
  have ht := (tendsto_log_atTop.comp tendsto_log_atTop).const_mul_atTop hm
  obtain ⟨x,hx,hl⟩ := ((eventually_all.mpr hC).and
    (ht.eventually_gt_atTop (M + ∑ t, C t))).exists
  have hs := sum_le_sum (s := univ) fun i _ => hx i
  rw [sum_sub_distrib,← Complex.re_sum,← corr_prod f f (fun i => (hf i).1.mult.map_one)
    (fun i => (hf i).1.mult.map_one),he,corr_self,Complex.ofReal_re,
    Fintype.sum_prod_type] at hs
  simp only [sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact hl.not_ge (sub_le_iff_le_add.mp (hs.trans (hM x)))

theorem BoundedExample.failure {a : Coeff} (h : BoundedExample a) : FactorFailure a :=
  factor_failure_of_bounded h.nontrivial h.diagonal

theorem BoundedExample.factors {a : Coeff} (h : BoundedExample a) : Factors a := by
  obtain ⟨_,_,_,hc,_⟩ := h.data
  exact hc.member.factors

end Selberg
