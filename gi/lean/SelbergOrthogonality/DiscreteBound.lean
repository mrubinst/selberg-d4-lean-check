module

public import SelbergOrthogonality.ContinuousBound
public import SelbergOrthogonality.Short

@[expose] public section

/-! # The operator bound at free primes -/

noncomputable section
open Real Filter MeasureTheory Set Finset
namespace Selberg

theorem rpow_quarter {x y r : ℝ} (hx : 0 < x) (hy : x/4 ≤ y) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    y ^ (-r) ≤ 4 * x ^ (-r) := by
  apply le_trans (rpow_le_rpow_of_nonpos (by positivity) hy (neg_nonpos.mpr hr))
  rw [div_rpow hx.le (by norm_num), rpow_neg (by norm_num : (0:ℝ) ≤ 4),div_inv_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) hr') (by positivity)

theorem interval_bound {p H C : ℝ} {f : ℝ → ℝ} (hH : 0 < H) (hC : 0 < C)
    (hm : Measurable f) (hf : ∀ x, f x ≠ 0 → p-H < x ∧ x ≤ p ∧ |f x| ≤ C) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi 0, f x ≤ H*C := by
  let g := (Set.Ioc (p-H) p).indicator (fun _ => C)
  have hg : Integrable g :=
    (integrableOn_const (C := C) (s := Set.Ioc (p-H) p) (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Ioc
  have hgn (x : ℝ) : 0 ≤ g x := Set.indicator_nonneg (fun _ _ => hC.le) _
  have h (x : ℝ) : ‖f x‖ ≤ g x := by
    by_cases hx : f x = 0
    · rw [hx,norm_zero]; exact hgn _
    obtain ⟨h₁,h₂,h₃⟩ := hf x hx
    unfold g
    rwa [Set.indicator_of_mem (show x ∈ Set.Ioc (p-H) p from ⟨h₁,h₂⟩),Real.norm_eq_abs]
  have hi := hg.mono' hm.aestronglyMeasurable (Eventually.of_forall h)
  refine ⟨hi.integrableOn, ?_⟩
  apply le_trans (integral_mono hi.integrableOn hg.integrableOn
    (fun x => (le_abs_self _).trans (by simpa using h x)))
  apply le_trans (integral_mono_measure Measure.restrict_le_self (Eventually.of_forall hgn) hg)
  unfold g
  rw [integral_indicator_const _ measurableSet_Ioc, volume_real_Ioc,
    sub_sub_cancel, max_eq_left hH.le, smul_eq_mul]

def Mode.tolerance (d : Mode) := 1 / (16 * d.spread * d.cost)
theorem Mode.tolerance_pos (d : Mode) : 0 < d.tolerance :=
  div_pos one_pos (mul_pos (mul_pos (by norm_num) d.spread_pos) d.cost_pos)

namespace Sampler
variable {d : Mode} {Y : ℝ} (A : Sampler d Y)

theorem free_integral (q : ℝ) {p : ℕ} (hy : Y ≤ (p:ℝ))
    (he : log p ^ 4 ≤ d.tolerance * (p:ℝ)^(d.β-d.σ)) :
    IntegrableOn (fun x : ℝ => A.column q (.inl p) (.inr x)) (Ioi 0) ∧
    ∫ x : ℝ in Ioi 0, A.column q (.inl p) (.inr x) ≤ ordinary p * (p:ℝ)^(-d.σ) / 4 := by
  have h₁ := (one_lt_two.trans_le A.base).trans_le hy
  have hp := zero_lt_one.trans h₁
  have hl := log_pos h₁
  have hw := d.width_pos hp
  have hC := d.cost_pos
  have hS := d.spread_pos
  let C := 4 * (p:ℝ)^(-d.β) * (d.cost * log p / d.width p)
  have h (x : ℝ) (hx : A.column q (.inl p) (.inr x) ≠ 0) :
      (p:ℝ) - d.spread*d.width p < x ∧ x ≤ p ∧ |A.column q (.inl p) (.inr x)| ≤ C := by
    have hd : A.D x p ≠ 0 := fun he => hx (by simp [column,he])
    have h₀ := A.base_pos.trans_le (A.loc hd).1
    obtain ⟨ha,hb,hc⟩ := A.bounded hd
    refine ⟨ha,hb,?_⟩
    rw [abs_of_nonneg (A.column_nonneg _ _ _),column,L_nat,pt_real,abs_neg]
    change (if 0 < x then x^(-d.β) else 0) * _ ≤ _
    rw [ite_eq_left h₀]
    exact mul_le_mul (rpow_quarter hp hc d.β_pos.le (by linarith [d.β_lt]))
      (A.size hd) (abs_nonneg _) (by positivity)
  obtain ⟨hi,h'⟩ := interval_bound (mul_pos hS hw) (show 0 < C by unfold C; positivity)
    ((A.column_measurable _ _).comp measurable_inr) h
  refine ⟨hi,h'.trans ?_⟩
  have hpow : (p:ℝ)^(-d.σ) = (p:ℝ)^(d.β-d.σ)*(p:ℝ)^(-d.β) := by
    rw [← rpow_add hp,show d.β-d.σ + -d.β = -d.σ by ring]
  have hh' : log p ^ 4 / d.tolerance ≤ (p:ℝ)^(d.β-d.σ) := (div_le_iff₀' d.tolerance_pos).mpr he
  rw [hpow]
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ (p:ℝ)^(-d.β))) (ordinary_nonneg p))
    (by norm_num : (0:ℝ) ≤ 4))
  unfold C ordinary Mode.tolerance
  exact le_of_eq (by field_simp; ring)

theorem free_sum (q : ℝ) {p : ℕ} (hy : Y ≤ (p:ℝ))
    (he : ∀ s : Finset ℕ, (∀ n ∈ s, (p:ℝ) - d.spread*d.width p < n ∧ (n:ℝ) ≤ p) →
      ∑ n ∈ s, d.u Y n ≤ d.tolerance * (d.spread*d.width p) / log p^4) :
    Summable (fun n : ℕ => A.column q (.inl p) (.inl n)) ∧
    ∑' n : ℕ, A.column q (.inl p) (.inl n) ≤ ordinary p * (p:ℝ)^(-d.σ) / 4 := by
  have h₁ := (one_lt_two.trans_le A.base).trans_le hy
  have hp := zero_lt_one.trans h₁
  have hl := log_pos h₁
  have hw := d.width_pos hp
  have hC := d.cost_pos
  have hS := d.spread_pos
  let s := (range p).filter fun n : ℕ => A.D n p ≠ 0
  have hz (n : ℕ) (hn : n ∉ s) : A.column q (.inl p) (.inl n) = 0 := by
    have hd : A.D n p = 0 := by
      by_contra hd
      exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.cast_lt.mp (A.loc hd).2.2.2.1),hd⟩)
    simp [column,hd]
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  let C := 4 * (p:ℝ)^(-d.σ) * (d.cost * log p / d.width p)
  have hh : ∑ n ∈ s, A.column q (.inl p) (.inl n) ≤ (∑ n ∈ s, d.u Y n)*C := by
    rw [sum_mul]
    refine sum_le_sum ?_
    intro n hn
    have hd := (mem_filter.mp hn).2
    have h₀ := A.base_pos.trans_le (A.loc hd).1
    rw [column,L_nat,pt_nat,abs_neg]
    change (d.u Y n * (n:ℝ)^(-d.σ)) * _ ≤ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (d.u_nonneg _ _)
    exact mul_le_mul (rpow_quarter hp (A.bounded hd).2.2 d.σ_nonneg
      (by linarith [d.σ_lt_β,d.β_lt])) (A.size hd) (abs_nonneg _) (by positivity)
  apply hh.trans
  have hsum := he s (fun n hn =>
    ⟨(A.bounded (mem_filter.mp hn).2).1,(A.bounded (mem_filter.mp hn).2).2.1⟩)
  apply le_trans (mul_le_mul_of_nonneg_right hsum (show 0 ≤ C by unfold C; positivity))
  unfold C Mode.tolerance ordinary
  exact le_of_eq (by field_simp; ring)

theorem free_bound (q : ℝ) {p : ℕ}
    (hy : Y ≤ (p:ℝ) ∧ p.Prime ∧ ¬ chosen p)
    (he : log p ^ 4 ≤ d.tolerance * (p:ℝ)^(d.β-d.σ))
    (hs : ∀ s : Finset ℕ, (∀ n ∈ s, (p:ℝ) - d.spread*d.width p < n ∧ (n:ℝ) ≤ p) →
      ∑ n ∈ s, d.u Y n ≤ d.tolerance * (d.spread*d.width p) / log p^4) :
    A.ColumnBound q (.inl p) := by
  obtain ⟨hi,hi'⟩ := A.free_integral q hy.1 he
  obtain ⟨ht,ht'⟩ := A.free_sum q hy.1 hs
  have h := mixed_integrable (A.column_measurable q (.inl p)) ht hi
  refine ⟨h,?_⟩
  rw [mixed_integral h]
  simp only [Mode.allowance,Sum.elim_inl,ite_eq_left hy]
  linarith

theorem other_bound (q : ℝ) {p : ℕ}
    (hy : ¬(Y ≤ (p:ℝ) ∧ p.Prime ∧ ¬ chosen p)) :
    A.ColumnBound q (.inl p) := by
  have hD (x : ℝ) : A.D x p = 0 := by
    by_contra h
    exact hy (A.supported h)
  have he : A.column q (.inl p) = 0 := by
    ext u
    simp [column,hD]
  simp [ColumnBound,he,Mode.allowance,hy]

end Sampler
theorem PrimeError.nat_bound (h : PrimeError) (d : Mode) :
    ∀ᶠ Y : ℝ in atTop, ∀ (A : Sampler d Y) (q : ℝ) (p : ℕ), A.ColumnBound q (.inl p) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (log_rpow_small 4 (sub_pos.mpr d.σ_lt_β) d.tolerance_pos)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (d.width_small (C := d.spread)
    (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h.short_sum d d.tolerance_pos,
    eventually_ge_atTop X,eventually_ge_atTop Z]
    with Y hs hYX hYZ A q p
  by_cases ha : Y ≤ (p:ℝ) ∧ p.Prime ∧ ¬ chosen p
  · apply A.free_bound q ha (hX p (hYX.trans ha.1))
    have hp := A.base_pos.trans_le ha.1
    apply hs p _ ha.1
    · exact le_mul_of_one_le_left (d.width_pos hp).le d.spread_ge
    · linarith only [hZ p (hYZ.trans ha.1)]
  · exact A.other_bound q ha

/-- One scale and one sampler work for all admissible prescribed coefficients. -/
theorem PrimeError.operator_exists (h : PrimeError) (d : Mode) :
    ∀ᶠ Y : ℝ in atTop, ∃ (A : Sampler d Y) (q : ℝ), 0 < q ∧ ∀ v, A.ColumnBound q v := by
  filter_upwards [h.sampler d,h.nat_bound d,eventually_ge_atTop (exp 2)] with Y hA hn hY
  obtain ⟨A⟩ := hA
  obtain ⟨q,hq,hb⟩ := A.real_bound hY
  refine ⟨A,q,hq,?_⟩
  rintro (p|y)
  · exact hn A q p
  · exact hb y

end Selberg
