module

public import SelbergOrthogonality.Envelope

@[expose] public section

/-! # Removing a large divisor from a smooth number -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem log_nat_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    log ((m*n : ℕ) : ℝ) = log m + log n := by
  rw [Nat.cast_mul, log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn)]

/-- Stop the product of prime divisors as soon as its logarithm reaches T. -/
theorem split_log {T M : ℝ} (hT : 0 < T) {n : ℕ} (hn : n ≠ 0)
    (hs : ∀ p ∈ n.primeFactors, log p ≤ M) (ht : T ≤ log n) :
    ∃ a b : ℕ, n = a*b ∧ T ≤ log a ∧ log a ≤ T+M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn' : n ≠ 1 := by
      rintro rfl
      simp at ht
      linarith
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn'
    have hm := hs p (Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩)
    obtain ⟨m,rfl⟩ := hd
    have hm' := right_ne_zero_of_mul hn
    by_cases h : T ≤ log m
    · obtain ⟨a,b,he,ha,hb⟩ := ih m (by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hm'))
        hm' (fun _ hp => hs _ (Nat.primeFactors_mono (dvd_mul_left ..) hn hp)) h
      exact ⟨a,p*b,by rw [he]; ring,ha,hb⟩
    · exact ⟨p*m,1, by simp,ht,by rw [log_nat_mul hp.ne_zero hm']; linarith⟩

def GoodDivisor (d : Mode) (Y x : ℝ) (n : ℕ) : Prop :=
  ∃ k : ℕ, k ∣ n ∧ Y ≤ (k:ℝ) ∧ (k:ℝ) ≤ d.width x ∧
    d.B Y n * (log x/10)^4 ≤ U k

theorem Mode.B_parts {d : Mode} {Y : ℝ} {a b : ℕ} (h : 0 < d.B Y (a*b)) :
    0 < d.B Y a ∧ 0 < d.B Y b := by
  rw [d.B_mul Y (d.B_support h).1] at h
  exact ⟨pos_of_mul_pos_left h (d.B_nonneg _ _),pos_of_mul_pos_right h (d.B_nonneg _ _)⟩

theorem good_of_parts {d : Mode} {Y x : ℝ} {a b : ℕ}
    (hx : 1 < x) (hn : 0 < d.B Y (a*b)) (hu : ((a*b:ℕ):ℝ) ≤ x)
    (ha : 0 < log a) (hb : d.δ * log x ≤ log b)
    (hk : d.B Y (a*b) * (log x/10)^4 ≤ U a) : GoodDivisor d Y x (a*b) := by
  have hz := (d.B_support hn).1.ne_zero
  have ha' := left_ne_zero_of_mul hz
  have hb' := right_ne_zero_of_mul hz
  have h₀ := zero_lt_one.trans hx
  refine ⟨a,dvd_mul_right ..,d.B_min (Mode.B_parts hn).1 ?_,?_,hk⟩
  · rintro rfl
    simp at ha
  · have h := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hu
    rw [log_nat_mul ha' hb'] at h
    rw [← log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha')) (d.width_pos h₀),
      Mode.width, log_rpow h₀]
    linarith

theorem smooth_small_parts {Y x : ℝ} {a b : ℕ} (hY : exp 2 ≤ Y) (hx : 1 < x)
    (hn : 0 < Mode.small.B Y (a*b)) (hu : ((a*b:ℕ):ℝ) ≤ x)
    (ha : log x/5 ≤ log a) (hb : log x/5 ≤ log b)
    (hle : Mode.small.B Y b ≤ Mode.small.B Y a) : GoodDivisor .small Y x (a*b) := by
  have hl := log_pos hx
  have h₀ : 0 ≤ log x/10 := by positivity
  apply good_of_parts hx hn hu (by linarith) (by norm_num [Mode.δ]; linarith)
  rw [Mode.B_mul _ _ (Mode.B_support _ hn).1]
  apply le_trans _ (B_square hY (Mode.B_parts hn).1)
  rw [sq]
  have := (Mode.B_parts hn).1
  gcongr
  linarith

theorem smooth_large_parts {Y x : ℝ} {a b c : ℕ} (hY : exp 2 ≤ Y) (hx : 1 < x)
    (hn : 0 < Mode.large.B Y (a*b*c)) (hu : ((a*b*c:ℕ):ℝ) ≤ x)
    (ha : log x/10 ≤ log a) (hb : log x/10 ≤ log b) (hc : log x/10 ≤ log c)
    (hle : Mode.large.B Y c ≤ Mode.large.B Y a)
    (hle' : Mode.large.B Y c ≤ Mode.large.B Y b) : GoodDivisor .large Y x (a*b*c) := by
  have hl := log_pos hx
  have h₀ : 0 ≤ log x/10 := by positivity
  have hs := (Mode.large.B_support hn).1
  have hab : Squarefree (a*b) := Squarefree.squarefree_of_dvd (dvd_mul_right ..) hs
  have ha' := left_ne_zero_of_mul hab.ne_zero
  have hb' := right_ne_zero_of_mul hab.ne_zero
  obtain ⟨hab',hc'⟩ := Mode.B_parts hn
  obtain ⟨h₁,h₂⟩ := Mode.B_parts hab'
  apply good_of_parts hx hn hu (by rw [log_nat_mul ha' hb']; linarith)
    (by norm_num [Mode.δ]; linarith)
  apply (sq_le_sq₀ (by positivity) (U_nonneg _)).mp
  rw [U_mul hab,mul_pow (U a) (U b),Mode.B_mul _ _ hs,Mode.B_mul _ _ hab]
  calc
    _ = Mode.large.B Y a ^ 2 * Mode.large.B Y b ^ 2 * Mode.large.B Y c *
        Mode.large.B Y c * (log x/10)^4 * (log x/10)^4 := by ring
    _ ≤ Mode.large.B Y a ^ 2 * Mode.large.B Y b ^ 2 * Mode.large.B Y a *
        Mode.large.B Y b * log a^4 * log b^4 := by gcongr
    _ = (Mode.large.B Y a ^ 3 * log a^4) * (Mode.large.B Y b ^ 3 * log b^4) := by ring
    _ ≤ _ := mul_le_mul (Mode.large.B_cube hY h₁) (Mode.large.B_cube hY h₂)
      (by positivity) (by positivity)

theorem split_pair {Y x : ℝ} {n : ℕ} (hY : exp 2 ≤ Y) (hx : 1 < x)
    (hn : 0 < Mode.small.B Y n) (hu : (n:ℝ) ≤ x)
    (hl : 9/10 * log x ≤ log n) (hs : ∀ p ∈ n.primeFactors, log p ≤ 1/2 * log x) :
    GoodDivisor .small Y x n := by
  have hz := (Mode.small.B_support hn).1.ne_zero
  have ht := log_pos hx
  obtain ⟨a,b,rfl,ha,ha'⟩ := split_log (show 0 < log x/5 by positivity) hz hs (by linarith)
  rw [log_nat_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)] at hl
  have hb : log x/5 ≤ log b := by linarith
  rcases le_total (Mode.small.B Y b) (Mode.small.B Y a) with h|h
  · exact smooth_small_parts hY hx hn hu ha hb h
  · rw [mul_comm a b] at hn hu ⊢
    exact smooth_small_parts hY hx hn hu hb ha h

theorem split_triple {Y x : ℝ} {n : ℕ} (hY : exp 2 ≤ Y) (hx : 1 < x)
    (hn : 0 < Mode.large.B Y n) (hu : (n:ℝ) ≤ x)
    (hl : 9/10 * log x ≤ log n) (hs : ∀ p ∈ n.primeFactors, log p ≤ 1/8 * log x) :
    GoodDivisor .large Y x n := by
  have hz := (Mode.large.B_support hn).1.ne_zero
  have ht : 0 < log x/10 := div_pos (log_pos hx) (by norm_num)
  obtain ⟨a,m,rfl,ha,ha'⟩ := split_log ht hz hs (by linarith)
  have hm := right_ne_zero_of_mul hz
  rw [log_nat_mul (left_ne_zero_of_mul hz) hm] at hl
  obtain ⟨b,c,rfl,hb,hb'⟩ := split_log ht hm
    (fun p hp => hs _ (Nat.primeFactors_mono (dvd_mul_left ..) hz hp)) (by linarith)
  rw [log_nat_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm)] at hl
  have hc : log x/10 ≤ log c := by linarith
  rcases le_total (Mode.large.B Y b) (Mode.large.B Y a) with h|h
  · rcases le_total (Mode.large.B Y c) (Mode.large.B Y b) with h'|h'
    · rw [← mul_assoc] at hn hu ⊢
      exact smooth_large_parts hY hx hn hu ha hb hc (h'.trans h) h'
    · rw [show a*(b*c) = a*c*b by ring] at hn hu ⊢
      exact smooth_large_parts hY hx hn hu ha hc hb h h'
  · rcases le_total (Mode.large.B Y c) (Mode.large.B Y a) with h'|h'
    · rw [← mul_assoc] at hn hu ⊢
      exact smooth_large_parts hY hx hn hu ha hb hc h' (h'.trans h)
    · rw [mul_comm a] at hn hu ⊢
      exact smooth_large_parts hY hx hn hu hb hc ha h h'

theorem smooth_divisor (d : Mode) {Y x : ℝ} {n : ℕ} (hY : exp 2 ≤ Y) (hx : 1 < x)
    (hn : 0 < d.B Y n) (hu : (n:ℝ) ≤ x) (hl : 9/10 * log x ≤ log n)
    (hs : ∀ p ∈ n.primeFactors, log p ≤ d.cutoff * log x) : GoodDivisor d Y x n := by
  cases d with
  | large => exact split_triple hY hx hn hu hl hs
  | small => exact split_pair hY hx hn hu hl hs

end Selberg
