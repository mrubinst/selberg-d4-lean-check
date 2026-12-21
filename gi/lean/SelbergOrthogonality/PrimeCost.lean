module

public import SelbergOrthogonality.Envelope

@[expose] public section

/-! # The cost of the possible large prime factors -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem Mode.b_le_cap (d : Mode) (Y : ℝ) (p : ℕ) : d.b Y p ≤ 2*d.cap p := by
  unfold Mode.b
  split
  · exact le_rfl
  · exact mul_nonneg zero_le_two (d.cap_nonneg _)

theorem PrimeError.prime_cost (h : PrimeError) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ y : ℝ, l^(7/10:ℝ) ≤ y-l → y ≤ 2*l →
      ∀ (d : Mode) (Y : ℝ),
      (∑ p ∈ thin l y, d.b Y p) ≤ ε * (y-l) / log l^4 ∧
      (∑ p ∈ window l y, d.b Y p) ≤ (4+ε) * (y-l) / log l^4 := by
  filter_upwards [h.count,h.thin_count,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop ((6*2^20)/ε),
    tendsto_log_atTop.eventually_ge_atTop 1] with l hc ht hl hk h₁ y hy hy' d Y
  have h₀ : 0 < l := by linarith
  have hn : 0 < log l := by linarith
  have hly : 0 ≤ y-l := (rpow_nonneg h₀.le _).trans hy
  have hk' : 6*2^20 ≤ ε * log l^14 := by
    rw [mul_comm ε, ← div_le_iff₀ hε]
    exact hk.trans (le_self_pow₀ h₁ (by decide))
  have hthin : (∑ p ∈ thin l y, d.b Y p) ≤ ε * (y-l) / log l^4 := by
    calc
      _ ≤ ∑ _p ∈ thin l y, 2*(2*log l)^20 := by
        refine sum_le_sum fun p hp => (d.b_le_cap Y p).trans ?_
        obtain ⟨⟨_,hp,hp'⟩,hch⟩ := mem_thin.mp hp
        rw [Mode.cap,ite_eq_left hch]
        gcongr
        split
        · exact pow_le_pow_left₀ (log_natCast_nonneg _)
            (log_double hl (hp'.trans hy') (h₀.trans hp)) _
        · positivity
      _ ≤ 3*(y-l)/log l^38 * (2*(2*log l)^20) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (ht _ hy hy').2 (by positivity)
      _ = (6 * 2^20)*(y-l)/log l^18 := by field_simp; ring
      _ ≤ (ε * log l^14)*(y-l)/log l^18 := by gcongr
      _ = _ := by field_simp
  refine ⟨hthin, ?_⟩
  have hfree : (∑ p ∈ free l y, d.b Y p) ≤ 4 * (y-l) / log l^4 := by
    calc
      _ ≤ ∑ _p ∈ free l y, 2*(log l^3)⁻¹ := by
        refine sum_le_sum fun p hp => (d.b_le_cap Y p).trans ?_
        obtain ⟨⟨_,hp,_⟩,hch⟩ := mem_free.mp hp
        rw [Mode.cap,ite_eq_right hch,ordinary]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_left₀ hn.le (log_le_log h₀ hp.le) _)) zero_le_two
      _ ≤ 2*(y-l)/log l * (2*(log l^3)⁻¹) := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (Nat.cast_le.mpr (card_filter_le _ _)) (hc y hy hy').2
      _ = _ := by field_simp; ring
  rw [← sum_filter_add_sum_filter_not _ chosen, add_mul, add_div, add_comm]
  exact add_le_add hfree hthin

theorem Mode.window_size (d : Mode) {x H m : ℝ} (hx : 1 < x)
    (hm : 0 < m) (hm' : x ^ d.cutoff ≤ x/m) (hw : d.width x ≤ H) (hH : H ≤ x/2) :
    ((x-H)/m)^(7/10:ℝ) ≤ x/m - (x-H)/m ∧ x/m ≤ 2*((x-H)/m) := by
  have hx₀ := zero_lt_one.trans hx
  have h₁ : x ^ d.δ ≤ (x/m) ^ (3/10:ℝ) := by
    apply le_trans (rpow_le_rpow_of_exponent_le hx.le d.short.le)
    rw [mul_comm, rpow_mul hx₀.le]
    exact rpow_le_rpow (by positivity) hm' (by norm_num)
  have h₂ : (x/m) ^ (7/10:ℝ) * x ^ d.δ ≤ x/m := by
    apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    rw [← rpow_add (by positivity),show (7/10:ℝ)+3/10 = 1 by norm_num,rpow_one]
  have hH' := (d.width_pos hx₀).trans_le hw
  constructor
  · calc
      _ ≤ (x/m)^(7/10:ℝ) := by
        apply rpow_le_rpow (div_nonneg (by linarith) hm.le) _ (by norm_num)
        gcongr
        linarith
      _ ≤ d.width x / m := by
        rw [d.width_eq hx₀, div_right_comm]
        exact (le_div_iff₀ (by positivity)).mpr h₂
      _ ≤ _ := by rw [sub_div]; linarith [div_le_div_of_nonneg_right hw hm.le]
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hm.le

theorem Mode.window_base (d : Mode) (X : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ m H : ℝ, 0 < m → x ^ d.cutoff ≤ x/m → H ≤ x/2 →
      X ≤ (x-H)/m ∧ log x / 16 ≤ log ((x-H)/m) := by
  filter_upwards [(tendsto_rpow_atTop d.cutoff_pos).eventually_ge_atTop (2*X),
    eventually_gt_atTop 1,tendsto_log_atTop.eventually_ge_atTop (16*log 2)]
    with x hx hx' hl m H hm hm' hH
  have hx₀ := zero_lt_one.trans hx'
  have hy : x ^ d.cutoff / 2 ≤ (x-H)/m := by
    rw [le_div_iff₀ hm, div_mul_eq_mul_div]
    linarith only [(le_div_iff₀ hm).mp hm',hH]
  refine ⟨by linarith,?_⟩
  apply le_trans _ (log_le_log (by positivity) hy)
  rw [log_div (by positivity) two_ne_zero, log_rpow hx₀]
  cases d <;> norm_num [Mode.cutoff] <;> linarith [log_pos hx']

theorem PrimeError.scaled_cost (h : PrimeError) (d : Mode) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ m H Y : ℝ, 0 < m → x ^ d.cutoff ≤ x/m →
      d.width x ≤ H → H ≤ x/2 →
      (∑ p ∈ thin ((x-H)/m) (x/m), d.b Y p) ≤ 16^4 * ε * H / log x^4 / m ∧
      (∑ p ∈ window ((x-H)/m) (x/m), d.b Y p) ≤ 16^4 * (4+ε) * H / log x^4 / m := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.prime_cost hε)
  filter_upwards [d.window_base X, eventually_gt_atTop 1] with x hb hx m H Y hm hm' hw hH
  obtain ⟨hl,hL⟩ := hb m H hm hm' hH
  have ht := d.window_size hx hm hm' hw hH
  obtain ⟨ha,hb'⟩ := hX _ hl _ ht.1 ht.2 d Y
  have h₁ := log_pos hx
  have h₂ := (d.width_pos (zero_lt_one.trans hx)).trans_le hw
  have bound {c : ℝ} (hc : 0 < c) :
      c * (x/m - (x-H)/m) / log ((x-H)/m)^4 ≤ 16^4 * c * H / log x^4 / m := by
    rw [show x/m - (x-H)/m = H/m by ring]
    apply le_trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity : 0 < (log x/16)^4) (pow_le_pow_left₀ (by positivity) hL _))
    exact le_of_eq (by field_simp)
  exact ⟨ha.trans (bound hε),hb'.trans (bound (by positivity))⟩

end Selberg
