module

public import SelbergOrthogonality.Amplitude
public import SelbergOrthogonality.Moment

@[expose] public section

/-! # A sparse set with the two prescribed main terms

Rounding cumulative masses and applying Abel's inequality allows every
selected prime to carry the full coefficient (log p)^20.
-/

noncomputable section
open Real Filter Finset
namespace Selberg

open Classical in
theorem round_with_weights (f w : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hw : ∀ n, 0 ≤ w n) (ha : Antitone w) :
    ∃ S : Set ℕ, (∀ p ∈ S, f p ≠ 0) ∧ ∀ n : ℕ,
      |(∑ p ∈ range n, if p ∈ S then w p else 0) - ∑ p ∈ range n, f p * w p| ≤ w 0 := by
  classical
  let a (n : ℕ) := ∑ p ∈ range n, f p
  let S := {p : ℕ | ⌊a p⌋₊ < ⌊a (p+1)⌋₊}
  let g := fun p => if p ∈ S then (1:ℝ) else 0
  have he (p : ℕ) : a (p+1) = a p + f p := sum_range_succ _ _
  have hn (p : ℕ) : 0 ≤ a p := sum_nonneg fun i _ => (hf i).1
  have hg (p : ℕ) : g p = (⌊a (p+1)⌋₊ : ℝ) - ⌊a p⌋₊ := by
    have h₁ := Nat.floor_mono (show a p ≤ a (p+1) by
      rw [he]; exact le_add_of_nonneg_right (hf _).1)
    have h₂ : ⌊a (p+1)⌋₊ ≤ ⌊a p⌋₊ + 1 := by
      rw [← Nat.floor_add_one (hn p)]
      exact Nat.floor_mono (by rw [he]; gcongr; exact (hf _).2)
    change (if ⌊a p⌋₊ < ⌊a (p+1)⌋₊ then (1:ℝ) else 0) = _
    split
    · rw [show ⌊a (p+1)⌋₊ = ⌊a p⌋₊ + 1 by omega,Nat.cast_add,Nat.cast_one]; ring
    · rw [show ⌊a (p+1)⌋₊ = ⌊a p⌋₊ by omega,sub_self]
  have hs (n : ℕ) : ∑ p ∈ range n, g p = ↑⌊a n⌋₊ := by
    simp_rw [hg,sum_range_sub (fun i => (⌊a i⌋₊ : ℝ))]
    simp [show a 0 = 0 by simp [a]]
  let e := fun p : ℕ => if p = 0 then (1:ℝ) else 0
  have hu (n : ℕ) : ∑ p ∈ range n, g p ≤ ∑ p ∈ range n, f p :=
    (hs n).le.trans (Nat.floor_le (hn n))
  have hl (n : ℕ) : ∑ p ∈ range n, f p ≤ ∑ p ∈ range n, (g p + e p) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [sum_add_distrib,hs]
      have hem : ∑ p ∈ range (n+1), e p = 1 := by simp [e]
      rw [hem]
      exact (Nat.lt_floor_add_one (a _)).le
  refine ⟨S,?_,fun n => ?_⟩
  · intro p hp hz
    change ⌊a p⌋₊ < ⌊a (p+1)⌋₊ at hp
    simp [he,hz] at hp
  have h₁ := abel_compare hu hw ha n
  have h₂ := abel_compare (g := fun p => g p + e p) hl hw ha n
  simp only [add_mul,sum_add_distrib] at h₂
  have h₃ : ∑ i ∈ range n, e i * w i ≤ w 0 := by
    cases n <;> simp [e,hw,ite_mul]
  have he' : ∑ p ∈ range n, @ite ℝ (p ∈ S) (Classical.propDecidable _) (w p) 0 =
      ∑ p ∈ range n, g p * w p := by
    apply sum_congr rfl
    intro p _
    by_cases hp : p ∈ S <;> simp [g,hp]
  rw [he']
  rw [abs_le]
  constructor <;> linarith [hw 0]

def floorWeight (p : ℕ) : ℝ :=
  let y := max (exp 40) (p:ℝ)
  log y ^ 40 / y

theorem floorWeight_nonneg (p : ℕ) : 0 ≤ floorWeight p := by
  unfold floorWeight
  dsimp
  positivity

theorem floorWeight_antitone : Antitone floorWeight := by
  intro i j hij
  apply logpow_antitone 40
  · simp
  · simp
  · exact max_le_max le_rfl (Nat.cast_le.mpr hij)

def fraction (Y : ℝ) (p : ℕ) :=
  if chosen p ∧ Y ≤ (p:ℝ) ∧ exp 40 ≤ (p:ℝ) ∧ |amplitude W p| ≤ log p ^ 20
  then (amplitude W p / log p ^ 20)^2 else 0

theorem fraction_bounds (Y : ℝ) (p : ℕ) : 0 ≤ fraction Y p ∧ fraction Y p ≤ 1 := by
  unfold fraction
  split
  next h =>
    have hl := (le_log_iff_exp_le ((exp_pos 40).trans_le h.2.2.1)).mpr h.2.2.1
    have hp : 0 < log p := by linarith
    have he : |amplitude W p / log p ^ 20| ≤ 1 := by
      rw [abs_div,abs_of_pos (by positivity : 0 < log p ^20),div_le_iff₀ (by positivity),one_mul]
      exact h.2.2.2
    exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ (abs_nonneg _) he 2⟩
  next => exact ⟨le_rfl,zero_le_one⟩

theorem PrimeError.fraction_diff (h : PrimeError) (Y : ℝ) :
    Summable fun p : ℕ => (if chosen p then (amplitude W p)^2 / (p:ℝ) else 0)
      - fraction Y p * floorWeight p := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((h.amplitude_bound shape_W 1).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Y))).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 40))))
  apply summable_of_ne_finset_zero (s := range N)
  intro p hp
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hN p (le_of_not_gt (mt mem_range.mpr hp))
  rw [one_mul] at h₁
  have hl := (le_log_iff_exp_le ((exp_pos 40).trans_le h₃)).mpr h₃
  have hl' : 0 < log p := by linarith
  by_cases hc : chosen p
  · simp only [fraction,hc,h₁,h₂,h₃,true_and,↓reduceIte,floorWeight,max_eq_right h₃]
    field_simp
    ring
  · simp [hc,fraction]

/-- This set is allowed to start beyond an arbitrary threshold. -/
theorem PrimeError.full_weight (h : PrimeError) (Y : ℝ) :
    ∃ S : Set ℕ, (∀ p ∈ S, chosen p ∧ Y ≤ (p:ℝ)) ∧
      ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |weight S x - W x| ≤ C := by
  classical
  obtain ⟨S,hS,hs⟩ := round_with_weights (fraction Y) floorWeight (fraction_bounds Y)
    floorWeight_nonneg floorWeight_antitone
  have hp (p : ℕ) (hp : p ∈ S) : chosen p ∧ Y ≤ (p:ℝ) ∧ exp 40 ≤ (p:ℝ) := by
    have ht := hS p hp
    unfold fraction at ht
    split at ht
    next h' => exact ⟨h'.1,h'.2.1,h'.2.2.1⟩
    next => contradiction
  refine ⟨S,fun p h' => ⟨(hp p h').1,(hp p h').2.1⟩,?_⟩
  have hw (x : ℝ) :
      weight S x = ∑ p ∈ range (⌊x⌋₊+1), if p ∈ S then floorWeight p else 0 := by
    unfold weight
    rw [← sum_on_primes (fun p => if p ∈ S then floorWeight p else 0) (by
      intro p hn
      rw [ite_eq_right (show p ∉ S from fun h' => hn (chosen_prime (hp p h').1))])]
    apply sum_congr rfl
    intro p _
    by_cases hp' : p ∈ S
    · simp [hp',floorWeight,max_eq_right (hp p hp').2.2]
    · simp [hp']
  let d := fun p : ℕ => (if chosen p then (amplitude W p)^2 / (p:ℝ) else 0)
    - fraction Y p * floorWeight p
  have hd : Summable d := h.fraction_diff Y
  obtain ⟨B,hB⟩ := h.mass_asymptotic shape_W
  refine ⟨floorWeight 0 + ∑' p, ‖d p‖ + B,?_⟩
  filter_upwards [hB] with x hx
  have he : mass W x - ∑ p ∈ range (⌊x⌋₊+1), fraction Y p * floorWeight p =
      ∑ p ∈ range (⌊x⌋₊+1), d p := by
    rw [mass,sum_on_primes _ (fun p hn => ite_eq_right (fun hc => hn (chosen_prime hc))),
      ← sum_sub_distrib]
  have hb := (norm_sum_le (range (⌊x⌋₊+1)) d).trans
    (hd.norm.sum_le_tsum _ fun p _ => norm_nonneg _)
  rw [← he,Real.norm_eq_abs] at hb
  rw [hw,abs_le]
  have h₁ := abs_le.mp (hs (⌊x⌋₊+1))
  have h₂ := abs_le.mp hb
  have h₃ := abs_le.mp hx
  constructor <;> linarith

end Selberg
