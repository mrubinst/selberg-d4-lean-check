module

public import SelbergOrthogonality.Cover
public import SelbergOrthogonality.PrimeCost

@[expose] public section

/-! # Uniform short interval estimate for the nonlinear term -/

noncomputable section
open Real Filter Finset
namespace Selberg

def cofactors (d : Mode) (Y x : ℝ) :=
  (divisorsIn Y x).filter fun k : ℕ => x ^ d.cutoff ≤ x/k

def roughWindow (x H : ℝ) (k : ℕ) := window ((x-H)/k) (x/k)

theorem rough_cover {d : Mode} {Y x H : ℝ} (hY : exp 2 ≤ Y) (hx : 1 < x)
    {n : ℕ} (hn : 0 < d.u Y n) (hn' : ¬ n.Prime) (hl : x-H < n) (hu : (n:ℝ) ≤ x)
    (hlog : 9/10 * log x ≤ log n) (hg : ¬ GoodDivisor d Y x n) :
    ∃ k ∈ cofactors d Y x, ∃ p ∈ roughWindow x H k,
      n = k*p ∧ d.u Y n ≤ U k * d.b Y p := by
  have hn₁ := hn.trans_le (d.u_le_B _ _)
  have hs := (d.B_support hn₁).1
  have h : ¬ ∀ p ∈ n.primeFactors, log p ≤ d.cutoff * log x :=
    fun h => hg (smooth_divisor d hY hx hn₁ hu hlog h)
  push Not at h
  obtain ⟨p,hp,hp'⟩ := h
  obtain ⟨hpr,⟨k,he⟩,hz⟩ := Nat.mem_primeFactors.mp hp
  rw [mul_comm] at he
  subst n
  have hk := left_ne_zero_of_mul hz
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hK : k ≠ 1 := by
    intro he
    rw [he, one_mul] at hn'
    exact hn' hpr
  have hy := d.B_min (Mode.B_parts hn₁).1 hK
  have hun : (k:ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero hz) (dvd_mul_right ..))).trans hu
  rw [Nat.cast_mul, mul_comm] at hu hl
  have hy' := (le_div_iff₀ hk').mpr hu
  have h₀ := zero_lt_one.trans hx
  have hcut : x ^ d.cutoff ≤ x/k := by
    apply le_trans _ hy'
    rw [← log_le_log_iff (rpow_pos_of_pos h₀ _) (Nat.cast_pos.mpr hpr.pos), log_rpow h₀]
    exact hp'.le
  refine ⟨k,mem_filter.mpr ⟨(mem_divisorsIn ((exp_pos _).trans_le hY)).mpr ⟨hy,hun⟩,hcut⟩,
    p, mem_window.mpr ⟨hpr,(div_lt_iff₀ hk').mpr hl,hy'⟩,rfl,(d.u_le_B _ _).trans ?_⟩
  rw [d.B_mul _ hs,show d.B Y p = d.b Y p from extend_prime _ hpr]
  exact mul_le_mul_of_nonneg_right (d.B_le_U hY _) (d.b_nonneg _ _)

theorem rough_sum {d : Mode} {Y x H ε : ℝ} (hY : exp 2 ≤ Y) (hx : 1 < x)
    (hH : 0 < H) (hε : 0 < ε)
    (ht : ∀ t : Finset ℕ, (∀ k ∈ t, Y ≤ (k:ℝ)) → ∑ k ∈ t, U k / k ≤ ε)
    (hc : ∀ k ∈ cofactors d Y x, (∑ p ∈ roughWindow x H k, d.b Y p) ≤
      16^4 * (4+ε) * H / log x^4 / k)
    {s : Finset ℕ} (hs : ∀ n ∈ s, 0 < d.u Y n ∧ ¬ n.Prime ∧
      x-H < n ∧ (n:ℝ) ≤ x ∧ 9/10 * log x ≤ log n ∧ ¬ GoodDivisor d Y x n) :
    ∑ n ∈ s, d.u Y n ≤ 16^4 * (4+ε) * H / log x^4 * ε := by
  have hY' := (exp_pos _).trans_le hY
  have ht' := ht (cofactors d Y x)
    (fun _ hk => ((mem_divisorsIn hY').mp (mem_filter.mp hk).1).1)
  have hl := log_pos hx
  apply le_trans _ (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 16^4 * (4+ε) * H / log x^4))
  apply le_trans (product_cover (t := cofactors d Y x) (r := roughWindow x H)
    (g := fun k p => U k * d.b Y p)
    (fun k p => mul_nonneg (U_nonneg k) (d.b_nonneg _ _)) (fun n hn => by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hs n hn
      exact rough_cover hY hx h₁ h₂ h₃ h₄ h₅ h₆))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro k hk
  rw [← mul_sum,← mul_div_assoc,mul_comm _ (U k), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hc k hk) (U_nonneg _)

theorem selected_sum {d : Mode} {Y x H : ℝ} {s : Finset ℕ}
    (hs : ∀ n ∈ s, 0 < d.u Y n ∧ n.Prime ∧ x-H < n ∧ (n:ℝ) ≤ x) :
    ∑ n ∈ s, d.u Y n ≤ ∑ p ∈ thin (x-H) x, d.b Y p := by
  apply le_trans (b := ∑ p ∈ s, d.b Y p)
  · apply sum_le_sum
    intro p hp
    exact (d.u_le_B _ _).trans (extend_prime _ (hs _ hp).2.1).le
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => d.b_nonneg _ _)
  intro n hn
  obtain ⟨h,hp,hl,hu⟩ := hs n hn
  apply mem_thin.mpr
  refine ⟨⟨hp,hl,hu⟩, ?_⟩
  by_contra h'
  rw [Mode.u, ite_eq_left ⟨hp,h'⟩] at h
  exact lt_irrefl _ h

/-- The interval may be enlarged arbitrarily up to half of x. The
constant tends to zero with Y, uniformly for every x ≥ Y. -/
theorem PrimeError.short_sum (h : PrimeError) (d : Mode) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ x H : ℝ, Y ≤ x → d.width x ≤ H → H ≤ x/2 →
      ∀ s : Finset ℕ, (∀ n ∈ s, x-H < n ∧ (n:ℝ) ≤ x) →
        ∑ n ∈ s, d.u Y n ≤ ε * H / log x^4 := by
  classical
  let e := min 1 (ε/500000)
  have he : 0 < e := by unfold e; positivity
  have hsmall : 16^4*e + 16^4*(4+e)*e + 20000*e ≤ ε := by
    have h₁ : e ≤ 1 := min_le_left .. 
    have h₂ : e ≤ ε/500000 := min_le_right ..
    linarith only [hε,h₂,mul_le_mul_of_nonneg_right h₁ he.le]
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.scaled_cost d he)
  filter_upwards [U_tail he,eventually_ge_atTop X,eventually_ge_atTop (exp 2),
    tendsto_log_atTop.eventually_ge_atTop (10*log 2)] with Y ht hYX hY hYL x H hxy hw hH s hs
  have hY₀ := (exp_pos _).trans_le hY
  have hx := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<2)).trans_le (hY.trans hxy)
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hH' := (d.width_pos hx₀).trans_le hw
  have hlog (n : ℕ) (hn : n ∈ s) : 9/10*log x ≤ log n := by
    have h₁ := log_le_log (by positivity : 0 < x/2) (by linarith [(hs n hn).1] : x/2 ≤ n)
    rw [log_div hx₀.ne' two_ne_zero] at h₁
    linarith only [h₁,hYL,log_le_log hY₀ hxy]
  have hc := hX x (hYX.trans hxy)
  have hc₁ : x ^ d.cutoff ≤ x/1 := by
    rw [div_one]
    exact rpow_le_self_of_one_le hx.le (by cases d <;> norm_num [Mode.cutoff])
  have hsel := (hc 1 H Y one_pos hc₁ hw hH).1
  simp only [div_one] at hsel
  have hc' (k : ℕ) (hk : k ∈ cofactors d Y x) :=
    (hc k H Y (hY₀.trans_le ((mem_divisorsIn hY₀).mp (mem_filter.mp hk).1).1)
      (mem_filter.mp hk).2 hw hH).2
  let t := s.filter fun n => 0 < d.u Y n
  let r := t.filter fun n => ¬ n.Prime
  have hr (n : ℕ) (hn : n ∈ r) : n ∈ s ∧ 0 < d.u Y n ∧ ¬ n.Prime := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₁).2,h₂⟩
  have ha : (∑ n ∈ t with n.Prime, d.u Y n) ≤ 16^4 * e * H / log x^4 := by
    apply le_trans _ hsel
    apply selected_sum
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    exact ⟨(mem_filter.mp h₁).2,h₂,hs n (mem_filter.mp h₁).1⟩
  have hb : (∑ n ∈ r with GoodDivisor d Y x n, d.u Y n) ≤ 20000 * e * H / log x^4 := by
    apply smooth_sum hY₀ ht hx hw (by linarith)
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have h' := hs n (hr n h₁).1
    exact ⟨h'.1,h'.2,h₂⟩
  have hd : (∑ n ∈ r with ¬ GoodDivisor d Y x n, d.u Y n) ≤
      16^4 * (4+e) * H / log x^4 * e := by
    apply rough_sum hY hx hH' he ht hc'
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    obtain ⟨hn,hn',hn''⟩ := hr n h₁
    exact ⟨hn',hn'',(hs n hn).1,(hs n hn).2,hlog n hn,h₂⟩
  have heq : ∑ n ∈ s, d.u Y n = ∑ n ∈ t, d.u Y n :=
    (sum_filter_of_ne (fun n _ hn => (d.u_nonneg _ _).lt_of_ne (Ne.symm hn))).symm
  rw [heq, ← sum_filter_add_sum_filter_not _ Nat.Prime,
    ← sum_filter_add_sum_filter_not r (GoodDivisor d Y x)]
  apply le_trans (add_le_add ha (add_le_add hb hd))
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsmall hH'.le) (by positivity : 0 ≤ log x^4))
  exact le_of_eq (by ring)

end Selberg
