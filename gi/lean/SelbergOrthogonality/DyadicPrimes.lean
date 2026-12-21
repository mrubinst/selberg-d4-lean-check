module

public import SelbergOrthogonality.Intervals
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! # Primes selected by their index in a dyadic interval

In each interval [2^j,2^(j+1)) count primes starting at one. Selecting
every j^37-th prime reserves a set containing every j^39-th prime.
The two unused powers of j give room for arbitrary fixed multiples. -/

noncomputable section
open Real Finset Filter
namespace Selberg

theorem sum_on_primes {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    (hf : ∀ p, ¬ Nat.Prime p → f p = 0) (x : ℝ) :
    ∑ p ∈ primesTo x, f p = ∑ p ∈ range (⌊x⌋₊ + 1), f p := by
  apply sum_subset
  · intro p h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_primesTo.mp h).2))
  · intro p hp hp'
    apply hf
    intro h
    exact hp' (mem_primesTo.mpr ⟨h, (Nat.le_floor_iff' h.ne_zero).mp
      (Nat.lt_succ_iff.mp (mem_range.mp hp))⟩)


namespace Dyadic

def band (p : ℕ) := Nat.log 2 p

def rank (j n : ℕ) := ((range n).filter fun p => p.Prime ∧ band p = j).card

/-- The rank at p+1 is the one-based position of a prime p. -/
def selected (d p : ℕ) : Prop := p.Prime ∧ (band p)^d ∣ rank (band p) (p+1)

instance (d p : ℕ) : Decidable (selected d p) := by unfold selected; infer_instance

def density (d p : ℕ) : ℝ := if p.Prime then ((band p:ℝ)^d)⁻¹ else 0

def indicator (d p : ℕ) : ℝ := if selected d p then 1 else 0

theorem band_spec {p j : ℕ} (hp : p ≠ 0) :
    band p = j ↔ 2^j ≤ p ∧ p < 2^(j+1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.pow_log_le_self 2 hp,Nat.lt_pow_succ_log_self one_lt_two _⟩
  exact fun h => Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2

theorem band_pos {p : ℕ} (hp : p.Prime) : 0 < band p := Nat.log_pos one_lt_two hp.two_le

theorem rank_eq (j n : ℕ) :
    rank j n = ((range n).filter fun p => p.Prime ∧ 2^j ≤ p ∧ p < 2^(j+1)).card := by
  unfold rank
  congr 1
  apply filter_congr
  intro p _
  by_cases hp : p.Prime
  · simp [hp,band_spec hp.ne_zero]
  simp [hp]

theorem selected_mono {d k p : ℕ} (hd : d ≤ k) (hp : selected k p) : selected d p :=
  ⟨hp.1,dvd_trans (pow_dvd_pow _ hd) hp.2⟩

theorem rank_succ (j n : ℕ) :
    rank j (n+1) = rank j n + if n.Prime ∧ band n = j then 1 else 0 := by
  simp only [rank,range_add_one,filter_insert]
  split <;> simp

theorem count (d j n : ℕ) :
    (∑ p ∈ range n, if band p = j then indicator d p else 0) =
      ((rank j n / j^d : ℕ) : ℝ) := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [sum_range_succ,ih,rank_succ]
    by_cases hn : band n = j
    · by_cases hp : n.Prime
      · simp [hn,hp,Nat.succ_div,indicator,selected,rank_succ]
      · simp [hp,indicator,selected]
    simp [hn]

theorem mass (d j n : ℕ) :
    (∑ p ∈ range n, if band p = j then density d p else 0) = rank j n / (j:ℝ)^d := by
  calc
    _ = ∑ _p ∈ (range n).filter (fun p => p.Prime ∧ band p = j), ((j:ℝ)^d)⁻¹ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : band p = j <;> simp [hp,density]
    _ = _ := by rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv]; rfl

theorem quotient_bounds (n r : ℕ) :
    ((n/r : ℕ) : ℝ) ≤ (n:ℝ)/r ∧ (n:ℝ)/r ≤ ((n/r : ℕ) : ℝ)+1 := by
  by_cases hr : r = 0
  · simp [hr]
  have hr' : 0 < (r:ℝ) := by positivity
  rw [le_div_iff₀ hr',div_le_iff₀ hr']
  constructor
  · exact_mod_cast Nat.div_mul_le_self n r
  exact_mod_cast (Nat.lt_mul_div_succ n (Nat.pos_of_ne_zero hr)).le.trans_eq
    (Nat.mul_comm r (n/r+1))

theorem prefix_le (d j n : ℕ) :
    (∑ p ∈ range n, if band p = j then indicator d p else 0) ≤
      ∑ p ∈ range n, if band p = j then density d p else 0 := by
  rw [count,mass,← Nat.cast_pow]
  exact (quotient_bounds _ _).1

theorem total_prefix (d n : ℕ) :
    (∑ p ∈ range n, indicator d p) ≤ ∑ p ∈ range n, density d p := by
  have h (f : ℕ → ℝ) : (∑ j ∈ range n, ∑ p ∈ range n, if band p = j then f p else 0) =
      ∑ p ∈ range n, f p := by
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    have hb : band p ∈ range n := mem_range.mpr ((Nat.log_le_self 2 p).trans_lt (mem_range.mp hp))
    simp [hb]
  rw [← h (indicator d),← h (density d)]
  exact sum_le_sum fun j _ => prefix_le d j n

theorem band_log {p : ℕ} (hp : p.Prime) :
    band p * log 2 ≤ log p ∧ log p < ((band p:ℝ)+1)*log 2 := by
  obtain ⟨h₁,h₂⟩ := (band_spec hp.ne_zero).mp (rfl : band p = band p)
  have h := log_le_log (by positivity : (0:ℝ)<2^band p) (show (2:ℝ)^band p ≤ p by exact_mod_cast h₁)
  have h' := log_lt_log (Nat.cast_pos.mpr hp.pos) (show (p:ℝ) < 2^(band p+1) by exact_mod_cast h₂)
  rw [log_pow] at h
  rw [log_pow,Nat.cast_add,Nat.cast_one] at h'
  exact ⟨h,h'⟩

theorem band_lower {p : ℕ} (hp : p.Prime) (hl : 4 ≤ log p) : log p ≤ band p := by
  have ht := mul_le_mul_of_nonneg_left (show log 2 ≤ 3/4 by linarith [log_two_lt_d9])
    (show (0:ℝ) ≤ (band p:ℝ)+1 by positivity)
  linarith [(band_log hp).2]

theorem density_le (d p : ℕ) (hl : 4 ≤ log p) : density d p ≤ (log p ^ d)⁻¹ := by
  rw [density]
  split
  next hp =>
    have h' : 0 < log p := by linarith
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h'.le (band_lower hp hl) d)
  exact inv_nonneg.mpr (pow_nonneg (log_natCast_nonneg _) _)

theorem bands {x y : ℝ} (_hx : 2 ≤ x) (hy : y ≤ 2*x) {p : ℕ} (hp : p ∈ window x y) :
    band p = band ⌊x⌋₊ ∨ band p = band ⌊x⌋₊ + 1 := by
  obtain ⟨hp,h₁,h₂⟩ := mem_window.mp hp
  have hj := Nat.lt_pow_succ_log_self (b := 2) one_lt_two ⌊x⌋₊
  have hx' : x < (2:ℝ)^(band ⌊x⌋₊+1) :=
    (Nat.lt_floor_add_one _).trans_le (by unfold band; exact_mod_cast hj)
  have hlt : p < 2^(band ⌊x⌋₊+1+1) := by
    have : (p:ℝ) < 2^(band ⌊x⌋₊+1+1) := by rw [pow_succ]; linarith
    exact_mod_cast this
  have hhi : band p < band ⌊x⌋₊+1+1 := (Nat.log_lt_iff_lt_pow one_lt_two hp.ne_zero).mpr hlt
  have hlo : band ⌊x⌋₊ ≤ band p := Nat.log_mono_right (Nat.floor_le_of_le h₁.le)
  omega

theorem band_error (d j : ℕ) {x y : ℝ} (h : x ≤ y) :
    |∑ p ∈ window x y, (if band p = j then indicator d p - density d p else 0)| ≤ 1 := by
  let f (p : ℕ) := if band p = j then indicator d p - density d p else 0
  have hz (p : ℕ) (hp : ¬ p.Prime) : f p = 0 := by simp [f,density,indicator,selected,hp]
  have hpre (n : ℕ) : -1 ≤ ∑ p ∈ range n, f p ∧ ∑ p ∈ range n, f p ≤ 0 := by
    have he (p : ℕ) : f p = (if band p = j then indicator d p else 0) -
        (if band p = j then density d p else 0) := by unfold f; split <;> simp
    simp only [he,sum_sub_distrib,count,mass,← Nat.cast_pow]
    have hq := quotient_bounds (rank j n) (j^d)
    constructor <;> linarith [hq.1,hq.2]
  change |∑ p ∈ window x y, f p| ≤ 1
  rw [sum_window f h,sum_on_primes f hz,sum_on_primes f hz,abs_le]
  constructor <;> linarith [(hpre (⌊y⌋₊+1)).1,(hpre (⌊x⌋₊+1)).2,
    (hpre (⌊x⌋₊+1)).1,(hpre (⌊y⌋₊+1)).2]

theorem discrepancy (d : ℕ) {x y : ℝ} (hx : 2 ≤ x) (h : x ≤ y) (hy : y ≤ 2*x) :
    |(((window x y).filter (selected d)).card : ℝ) - ∑ p ∈ window x y, density d p| ≤ 2 := by
  let j := band ⌊x⌋₊
  let E (k p : ℕ) := if band p = k then indicator d p - density d p else 0
  have he : (((window x y).filter (selected d)).card : ℝ) - ∑ p ∈ window x y, density d p =
      (∑ p ∈ window x y, E j p) + ∑ p ∈ window x y, E (j+1) p := by
    rw [← sum_boole,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rcases bands hx hy hp with h'|h' <;> simp [E,indicator,j,h']
  rw [he]
  exact (abs_add_le _ _).trans ((add_le_add (band_error d j h)
    (band_error d (j+1) h)).trans (by norm_num))

theorem density_window (d : ℕ) {x y : ℝ} (hx : 2 ≤ x) (hl : 4 ≤ log x) (hy : y ≤ 2*x) :
    (window x y).card / (2 * log x)^d ≤ ∑ p ∈ window x y, density d p ∧
      ∑ p ∈ window x y, density d p ≤ (window x y).card / log x^d := by
  have hl' : 0 < log x := by linarith
  have hxx : 0 < x := by linarith
  have bounds (p : ℕ) (hp : p ∈ window x y) :
      ((2*log x)^d)⁻¹ ≤ density d p ∧ density d p ≤ (log x ^ d)⁻¹ := by
    obtain ⟨hp,hpx,hpy⟩ := mem_window.mp hp
    have hL := log_le_log hxx hpx.le
    have hU := log_le_log (hxx.trans hpx) (hpy.trans hy)
    rw [log_mul two_ne_zero hxx.ne'] at hU
    have hb : 0 < (band p:ℝ) := Nat.cast_pos.mpr (band_pos hp)
    have hb' : (band p:ℝ) ≤ 2*log x := by
      linarith [(band_log hp).1,log_two_lt_d9,
        mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ log 2 by linarith [log_two_gt_d9]) hb.le]
    rw [density,ite_eq_left hp]
    exact ⟨inv_anti₀ (by positivity) (pow_le_pow_left₀ hb.le hb' _),
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hl'.le (hL.trans (band_lower hp (hl.trans hL))) _)⟩
  have h₁ := sum_le_sum (s := window x y) (fun p hp => (bounds p hp).1)
  have h₂ := sum_le_sum (s := window x y) (fun p hp => (bounds p hp).2)
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem selected_count (h : PrimeError) (d : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ^ (7/10 : ℝ) ≤ y-x → y ≤ 2*x →
      (y-x)/(2^(d+3) * log x^(d+1)) ≤ (((window x y).filter (selected d)).card : ℝ) ∧
      (((window x y).filter (selected d)).card : ℝ) ≤ 3*(y-x)/log x^(d+1) := by
  filter_upwards [h.count,eventually_ge_atTop 2,tendsto_log_atTop.eventually_ge_atTop 4,
    log_rpow_small (d+1) (by norm_num : (0:ℝ)<7/10)
      (by positivity : (0:ℝ)<1/(2*2^(d+3)))]
    with x hc hx hl hs y hy hy'
  have hL : 0 < log x := by linarith
  have hxy : x ≤ y := by linarith [rpow_nonneg (by linarith : 0 ≤ x) (7/10)]
  have he := abs_le.mp (discrepancy d hx hxy hy')
  obtain ⟨hr,hr'⟩ := density_window d hx hl hy'
  obtain ⟨hc,hc'⟩ := hc y hy hy'
  have h₁ := (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ (2 * log x)^d)).trans hr
  have h₂ := hr'.trans (div_le_div_of_nonneg_right hc' (by positivity : 0 ≤ log x^d))
  rw [div_div] at h₁
  have h₃ : 2 ≤ (y-x)/(2^(d+3) * log x^(d+1)) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hs
    rw [le_div_iff₀ (by positivity)]
    linarith only [hy,hs]
  have h₄ : (y-x)/(4*log x*(2*log x)^d) = 2*((y-x)/(2^(d+3) * log x^(d+1))) := by
    rw [mul_pow,pow_add,pow_succ]
    field_simp
    ring
  have h₅ : 2*(y-x)/log x/log x^d = 2*((y-x)/log x^(d+1)) := by
    rw [pow_succ]
    field_simp
  have h₆ : (y-x)/(2^(d+3) * log x^(d+1)) ≤ (y-x)/log x^(d+1) := by
    apply div_le_div_of_nonneg_left (by linarith) (by positivity)
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  constructor
  · linarith only [he,h₁,h₃,h₄]
  · rw [show 3*(y-x)/log x^(d+1) = 3*((y-x)/log x^(d+1)) by ring]
    linarith only [he,h₂,h₃,h₅,h₆]

end Dyadic
end Selberg
