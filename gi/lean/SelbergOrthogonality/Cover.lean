module

public import SelbergOrthogonality.Smooth

@[expose] public section

/-! # Counting multiples of divisors in a short interval -/

noncomputable section
open Real Filter Finset
namespace Selberg

/-- A cover by products, with nonnegative weights on the covering pairs. -/
theorem product_cover {s t : Finset ℕ} {r : ℕ → Finset ℕ}
    {f : ℕ → ℝ} {g : ℕ → ℕ → ℝ} (hg : ∀ k m, 0 ≤ g k m)
    (h : ∀ n ∈ s, ∃ k ∈ t, ∃ m ∈ r k, n = k*m ∧ f n ≤ g k m) :
    ∑ n ∈ s, f n ≤ ∑ k ∈ t, ∑ m ∈ r k, g k m := by
  classical
  let S := t.sigma (α := fun _ => ℕ) r
  have he : ∀ n, ∃ z : Σ _ : ℕ, ℕ, n ∈ s →
      z ∈ S ∧ n = z.1*z.2 ∧ f n ≤ g z.1 z.2 := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨k,hk,m,hm,h₁,h₂⟩ := h n hn
      exact ⟨⟨k,m⟩,fun _ => ⟨mem_sigma.mpr ⟨hk,hm⟩,h₁,h₂⟩⟩
    · exact ⟨⟨0,0⟩,fun h => False.elim (hn h)⟩
  choose z hz using he
  rw [← sum_sigma t r (fun z : Σ _ : ℕ, ℕ => g z.1 z.2)]
  refine sum_le_sum_of_injOn z ?_ ?_ (fun n hn => (hz n hn).2.2)
    (fun a _ _ => hg a.1 a.2)
  · intro a ha b hb h
    exact (hz a ha).2.1.trans (by rw [h, ← (hz b hb).2.1])
  · intro z' h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact (hz n hn).1

def multiples (x H : ℝ) (k : ℕ) := Ioc ⌊(x-H)/k⌋₊ ⌊x/k⌋₊

theorem mem_multiples {x H : ℝ} {k m : ℕ} (hk : 0 < (k:ℝ)) (hH : H ≤ x)
    (hl : x-H < ((k*m:ℕ):ℝ)) (hu : ((k*m:ℕ):ℝ) ≤ x) : m ∈ multiples x H k := by
  rw [multiples, mem_Ioc, Nat.floor_lt (div_nonneg (sub_nonneg.mpr hH) hk.le)]
  rw [Nat.cast_mul, mul_comm] at hl hu
  exact ⟨(div_lt_iff₀ hk).mpr hl, Nat.le_floor ((le_div_iff₀ hk).mpr hu)⟩

theorem card_multiples {x H : ℝ} {k : ℕ} (hk : 0 < (k:ℝ)) (hk' : (k:ℝ) ≤ H) :
    ((multiples x H k).card : ℝ) ≤ 2*H/k := by
  have hH := hk.trans_le hk'
  rw [multiples, Nat.card_Ioc]
  by_cases h : ⌊(x-H)/k⌋₊ ≤ ⌊x/k⌋₊
  · rw [Nat.cast_sub h]
    by_cases hx : 0 ≤ x
    · have h₁ := Nat.floor_le (div_nonneg hx hk.le)
      have h₂ := Nat.lt_floor_add_one ((x-H)/k)
      have h₃ : 1 ≤ H/k := (one_le_div hk).mpr hk'
      rw [sub_div] at h₂ ⊢
      rw [mul_div_assoc]
      linarith
    · rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_le.mp hx).le hk.le),
        Nat.cast_zero]
      exact le_trans (sub_nonpos.mpr (by positivity)) (by positivity)
  · rw [Nat.sub_eq_zero_of_le (not_le.mp h).le, Nat.cast_zero]
    positivity

def divisorsIn (Y H : ℝ) := (Icc 1 ⌊H⌋₊).filter fun k : ℕ => Y ≤ (k:ℝ)

theorem mem_divisorsIn {Y H : ℝ} {k : ℕ} (hY : 0 < Y) :
    k ∈ divisorsIn Y H ↔ Y ≤ (k:ℝ) ∧ (k:ℝ) ≤ H := by
  rw [divisorsIn, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂⟩
    exact ⟨h₂,(Nat.le_floor_iff' (Nat.ne_of_gt h₀)).mp h₁⟩
  · rintro ⟨h₀,h₁⟩
    exact ⟨⟨Nat.cast_pos.mp (hY.trans_le h₀), Nat.le_floor h₁⟩,h₀⟩

theorem smooth_sum {d : Mode} {x H Y ε : ℝ} (hY : 0 < Y)
    (hε : ∀ t : Finset ℕ, (∀ k ∈ t, Y ≤ (k:ℝ)) → ∑ k ∈ t, U k / k ≤ ε)
    (hx : 1 < x) (hw : d.width x ≤ H) (hH : H ≤ x)
    {s : Finset ℕ} (hs : ∀ n ∈ s, x-H < n ∧ (n:ℝ) ≤ x ∧ GoodDivisor d Y x n) :
    ∑ n ∈ s, d.u Y n ≤ 20000 * ε * H / log x^4 := by
  have hl := log_pos hx
  have hH' := (d.width_pos (zero_lt_one.trans hx)).trans_le hw
  let t := divisorsIn Y H
  have ht (k : ℕ) (hk : k ∈ t) := (mem_divisorsIn hY).mp hk
  have h₁ : ∑ n ∈ s, d.u Y n * (log x/10)^4 ≤ ∑ k ∈ t, ∑ _m ∈ multiples x H k, U k := by
    apply product_cover (g := fun k _ => U k) (fun k _ => U_nonneg _)
    intro n hn
    obtain ⟨hl,hu,k,hd,hk,hk',h₃⟩ := hs n hn
    obtain ⟨m,rfl⟩ := hd
    exact ⟨k, (mem_divisorsIn hY).mpr ⟨hk,hk'.trans hw⟩, m,
      mem_multiples (hY.trans_le hk) hH hl hu, rfl,
      (mul_le_mul_of_nonneg_right (d.u_le_B _ _) (by positivity)).trans h₃⟩
  have h₂ : ∑ k ∈ t, ∑ _m ∈ multiples x H k, U k ≤ 2*H*ε := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hε t (fun k hk => (ht k hk).1)) (by positivity : 0 ≤ 2*H))
    rw [mul_sum]
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨hl,hu⟩ := ht k hk
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (card_multiples (hY.trans_le hl) hu) (U_nonneg _)
  rw [← sum_mul,div_pow] at h₁
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂]

end Selberg
