module

public import SelbergOrthogonality.DyadicPrimes

@[expose] public section

/-! # A thin set of primes with bounded discrepancy in every interval -/

noncomputable section
open Real Filter Finset
namespace Selberg

def rate := Dyadic.density 37

def chosen := Dyadic.selected 37

instance (p : ℕ) : Decidable (chosen p) := inferInstanceAs (Decidable (Dyadic.selected 37 p))

/-- The set S of Section 3. -/
def prescribedPrime := Dyadic.selected 39

instance (p : ℕ) : Decidable (prescribedPrime p) :=
  inferInstanceAs (Decidable (Dyadic.selected 39 p))

theorem prescribed_chosen {p : ℕ} (h : prescribedPrime p) : chosen p :=
  Dyadic.selected_mono (by decide : 37 ≤ 39) h

def thin (x y : ℝ) := (window x y).filter chosen

def free (x y : ℝ) := (window x y).filter (fun p => ¬ chosen p)

@[simp] theorem mem_thin {p : ℕ} {x y : ℝ} :
    p ∈ thin x y ↔ (p.Prime ∧ x < p ∧ (p : ℝ) ≤ y) ∧ chosen p := by
  simp [thin]

@[simp] theorem mem_free {p : ℕ} {x y : ℝ} :
    p ∈ free x y ↔ (p.Prime ∧ x < p ∧ (p : ℝ) ≤ y) ∧ ¬ chosen p := by
  simp [free]

theorem rate_bounds (p : ℕ) : 0 ≤ rate p ∧ rate p ≤ 1 := by
  unfold rate Dyadic.density
  split
  next hp =>
    exact ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀
      (Nat.one_le_cast.mpr (Dyadic.band_pos hp)))⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem chosen_prime {p : ℕ} (hp : chosen p) : p.Prime := hp.1

theorem PrimeError.thin_count (h : PrimeError) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ^ (7/10 : ℝ) ≤ y-x → y ≤ 2*x →
      (y-x)/(2^40 * log x^38) ≤ ((thin x y).card : ℝ) ∧
      ((thin x y).card : ℝ) ≤ 3*(y-x)/log x^38 :=
  Dyadic.selected_count h 37

theorem PrimeError.prescribed_count (h : PrimeError) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ^ (7/10 : ℝ) ≤ y-x → y ≤ 2*x →
      (y-x)/(2^42 * log x^40) ≤ (((window x y).filter prescribedPrime).card : ℝ) ∧
      (((window x y).filter prescribedPrime).card : ℝ) ≤ 3*(y-x)/log x^40 :=
  Dyadic.selected_count h 39

theorem PrimeError.free_count (h : PrimeError) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ^ (7/10 : ℝ) ≤ y-x → y ≤ 2*x →
      (y-x)/(8 * log x) ≤ ((free x y).card : ℝ) := by
  filter_upwards [h.count, h.thin_count, eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop 24]
    with x hc ht hx hl y hy hy'
  have hL : 0 < log x := by linarith
  have h₀ := rpow_nonneg (le_trans zero_le_one hx) (7/10)
  have hp : 24 ≤ log x^37 :=
    hl.trans (le_self_pow₀ (by linarith) (by decide))
  have h₁ : 3*(y-x)/log x^38 ≤ (y-x)/(8*log x) := by
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hp
      (mul_nonneg (show 0 ≤ y-x by linarith) hL.le)]
  have h₂ : ((thin x y).card : ℝ) + (free x y).card = (window x y).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := window x y) chosen
  have h₃ := (ht y hy hy').2.trans h₁
  have h₄ := (hc y hy hy').1
  rw [show (y-x)/(4*log x) = 2*((y-x)/(8*log x)) by field_simp; ring] at h₄
  linarith only [h₂,h₃,h₄]

end Selberg
