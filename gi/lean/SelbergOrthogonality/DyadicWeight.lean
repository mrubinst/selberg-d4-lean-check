module

public import SelbergOrthogonality.BlockExpansion

@[expose] public section

/-! # Both logarithmic moments of the set S in Lemma 3.1 -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem prescribed_moment :
    Summable (fun p : ℕ => (if prescribedPrime p then log p ^ 34 else 0) / (p:ℝ)) := by
  apply Summable.of_norm_bounded_eventually_nat chosen_moment
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (exp 1)] with p hp
  have hl := (le_log_iff_exp_le ((exp_pos _).trans_le hp)).mpr hp
  rw [Real.norm_of_nonneg (by split <;> positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : prescribedPrime p
  · rw [ite_eq_left h,ite_eq_left (prescribed_chosen h)]
    exact pow_le_pow_right₀ hl (by decide)
  rw [ite_eq_right h]
  split
  · exact pow_nonneg (log_natCast_nonneg _) _
  exact le_rfl

theorem Shape.bounded_error {φ f : ℝ → ℝ} (hφ : Shape φ) (hf : Monotone f)
    (hs : Summable (fun j : ℕ =>
      (f (2^(j+1)) - f (2^j)) - (φ (2^(j+1)) - φ (2^j)))) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, |f x - φ x| ≤ B := by
  let E (j : ℕ) := f (2^j) - φ (2^j)
  let d (j : ℕ) := E (j+1) - E j
  have hd : Summable d := hs.congr (fun j => by unfold d E; ring)
  let D := (∑' i, ‖d i‖) + |E 0|
  have hE (j : ℕ) : |f (2^j) - φ (2^j)| ≤ D := by
    have he := (norm_sum_le (range j) d).trans (hd.norm.sum_le_tsum _ (fun i _ => norm_nonneg _))
    rw [show ∑ i ∈ range j, d i = E j - E 0 from sum_range_sub E j,Real.norm_eq_abs] at he
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub (E j) (E 0)).trans he)
  obtain ⟨C,_,hC⟩ := hφ
  obtain ⟨M,hM⟩ := eventually_atTop.mp (dyadic_top.eventually hC)
  refine ⟨D + C,?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ)^M),eventually_ge_atTop 1] with x hx hx'
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx' one_lt_two
  have hm : M ≤ j := by
    by_contra! he
    exact hj'.not_ge ((pow_le_pow_right₀ one_le_two he).trans hx)
  have hh := hM j hm x hj (by rw [mul_comm]; simpa [pow_succ] using hj'.le)
  have hu := (hM j hm _ (hj.trans hj'.le) (by rw [pow_succ, mul_comm])).2
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hE j),abs_le.mp (hE (j+1)),
    hf hj,hf hj'.le,hh.1,hh.2,hu]

theorem weight_mono (S : Set ℕ) : Monotone (weight S) := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg (primesTo_mono h)
  intro p _ _
  split <;> positivity

theorem PrimeError.prescribed_weight (h : PrimeError) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |weight {p | prescribedPrime p} x - W x| ≤ C := by
  apply shape_W.bounded_error (weight_mono _)
  obtain ⟨C,_,hc⟩ := Dyadic.integral_expansion
  apply Summable.of_norm_bounded_eventually_nat
    (Dyadic.error_summable.add ((summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left C))
  filter_upwards [Dyadic.weight_step h,eventually_ge_atTop 1] with j he hj
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ (Dyadic.integralMain j) _).trans (add_le_add he (hc j hj))

def prescribedSet (Y : ℝ) : Set ℕ := {p | prescribedPrime p ∧ Y ≤ (p:ℝ)}

theorem PrimeError.prescribed_weight_from (h : PrimeError) (Y : ℝ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |weight (prescribedSet Y) x - W x| ≤ C := by
  classical
  let w (S : Set ℕ) (p : ℕ) := if p ∈ S then log p ^ 40 / (p:ℝ) else 0
  let d (p : ℕ) := w (prescribedSet Y) p - w {p | prescribedPrime p} p
  have hd : Summable d := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually_ge_atTop Y)
    apply summable_of_ne_finset_zero (s := range N)
    intro p hp
    have hy := hN p (le_of_not_gt (mt mem_range.mpr hp))
    by_cases h' : prescribedPrime p <;> simp [d,w,prescribedSet,hy,h']
  obtain ⟨C,hC⟩ := h.prescribed_weight
  refine ⟨(∑' p, ‖d p‖) + C,?_⟩
  filter_upwards [hC] with x hx
  apply (abs_sub_le _ _ _).trans
  refine add_le_add ?_ hx
  have he := (norm_sum_le (primesTo x) d).trans (hd.norm.sum_le_tsum _ (fun _ _ => norm_nonneg _))
  rw [Real.norm_eq_abs] at he
  unfold weight
  rw [← sum_sub_distrib]
  exact he

/-- The short-interval assertions of Lemma 3.1, with explicit constants. -/
theorem PrimeError.prescribed_interval (h : PrimeError) :
    ∀ᶠ y : ℝ in atTop, ∀ H : ℝ, y^(7/10:ℝ) ≤ H → H ≤ y^(99/100:ℝ) →
      (((window y (y+H)).filter prescribedPrime).card : ℝ) ≤ 3*H/log y^40 ∧
      H/(8*log y) ≤ (((window y (y+H)).filter (fun p => ¬ prescribedPrime p)).card : ℝ) ∧
      (((window y (y+H)).filter (fun p => ¬ prescribedPrime p)).card : ℝ) ≤ 2*H/log y := by
  filter_upwards [h.prescribed_count,h.count,h.free_count,eventually_ge_atTop 1]
    with y hs ht hf hy H hl hu
  have ha : y^(7/10:ℝ) ≤ y+H-y := by linarith
  have hb : y+H ≤ 2*y := by
    linarith [rpow_le_self_of_one_le hy (by norm_num : (99/100:ℝ) ≤ 1)]
  have hc := (hs _ ha hb).2
  have hd := (ht _ ha hb).2
  have he := hf _ ha hb
  rw [add_sub_cancel_left] at hc hd he
  refine ⟨hc,he.trans (Nat.cast_le.mpr (card_le_card ?_)),
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hd⟩
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,fun h' => hp' (prescribed_chosen h')⟩

end Selberg
