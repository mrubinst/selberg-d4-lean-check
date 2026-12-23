import SelbergFPRS.Change.Majorant

/-!
# Change module: counting lemmas for Lemma 8.1

* integers of a short interval `(X - H, X]` divisible by `d`: at most `H/d + 1`;
* for fixed `m`, the `k > p^{1/4}` with `k³ m` in the interval: at most `H / p^{1/2} + 1` (8.7);
* the pointwise splitting of `cubeInd` into small prime powers and large cubes.
-/

noncomputable section
open Real Finset
open scoped Classical

namespace SF
namespace ChangeAux

lemma mem_Ioc_floor {a b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊) :
    a < n ∧ (n : ℝ) ≤ b := by
  obtain ⟨h1, h2⟩ := mem_Ioc.1 hn
  exact ⟨Nat.lt_of_floor_lt h1, (Nat.le_floor_iff hb).1 h2⟩

/-- Multiples of `d` in a short interval. -/
lemma card_mult_le (I : Finset ℕ) {X H : ℝ} (hH : 0 ≤ H)
    (hI : ∀ n ∈ I, X - H < n ∧ (n : ℝ) ≤ X) {d : ℕ} (hd : 0 < d) {N : ℕ}
    (hIN : ∀ n ∈ I, n ≤ N) :
    ((I.filter (fun n => d ∣ n)).card : ℝ) ≤ H / d + 1 := by
  set T := (range (N + 1)).filter (fun m => d * m ∈ I)
  have h1 : (I.filter (fun n => d ∣ n)).card ≤ T.card := by
    refine card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      obtain ⟨hnI, hdn⟩ := mem_filter.1 hn
      refine mem_filter.2 ⟨mem_range.2 ?_, ?_⟩
      · exact Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (hIN n hnI))
      · rw [Nat.mul_div_cancel' hdn]; exact hnI
    · intro n hn m hm h
      simp only at h
      rw [← Nat.div_mul_cancel (mem_filter.1 hn).2, ← Nat.div_mul_cancel (mem_filter.1 hm).2, h]
  have h2 : (T.card : ℝ) ≤ H / d + 1 := by
    refine card_le_of_spread T (by exact_mod_cast hd) hH ?_
    intro a ha b hb _
    have ha' := hI _ (mem_filter.1 ha).2
    have hb' := hI _ (mem_filter.1 hb).2
    push_cast at ha' hb'
    nlinarith
  exact (Nat.cast_le.2 h1).trans h2

lemma rpow_quarter_sq {u : ℝ} (hu : 0 ≤ u) : (u ^ ((1 : ℝ) / 4)) ^ 2 = u ^ ((1 : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num

/-- (8.7): for fixed `m`, the `k > p^{1/4}` with `k³ m` in a short interval. -/
lemma card_cube_m_le (I : Finset ℕ) {X H : ℝ} (hH : 0 ≤ H) (hXH : 0 ≤ X - H)
    (hI : ∀ n ∈ I, X - H < n ∧ (n : ℝ) ≤ X) {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    (((range (p + 1)).filter (fun k : ℕ => (p : ℝ) ^ ((1 : ℝ) / 4) < k ∧ k ^ 3 * m ∈ I)).card : ℝ)
      ≤ H / (p : ℝ) ^ ((1 : ℝ) / 2) + 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine card_le_of_spread _ (Real.rpow_pos_of_pos hp0 _) hH ?_
  intro a ha b hb hab
  obtain ⟨-, ha1, ha2⟩ := mem_filter.1 ha
  obtain ⟨-, -, hb2⟩ := mem_filter.1 hb
  have ha' := hI _ ha2
  have hb' := hI _ hb2
  push_cast at ha' hb'
  have hm : (1 : ℝ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at ha'; linarith
    · exact_mod_cast h
  have hq0 : 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hp0.le _
  have hsq : (p : ℝ) ^ ((1 : ℝ) / 2) ≤ (a : ℝ) ^ 2 := by
    rw [← rpow_quarter_sq hp0.le]
    exact pow_le_pow_left₀ hq0 ha1.le 2
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hd : 0 ≤ (b : ℝ) - a := by linarith
  have h1 : ((b : ℝ) - a) * (p : ℝ) ^ ((1 : ℝ) / 2) ≤ ((b : ℝ) - a) * (a : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hd
  have h2 : ((b : ℝ) - a) * (a : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 - (a : ℝ) ^ 3 := by
    have e : (b : ℝ) ^ 3 - a ^ 3 - (b - a) * a ^ 2 = (b - a) * (b ^ 2 + a * b) := by ring
    have : 0 ≤ ((b : ℝ) - a) * (b ^ 2 + a * b) := mul_nonneg hd (by positivity)
    linarith
  have h3 : (b : ℝ) ^ 3 - (a : ℝ) ^ 3 ≤ ((b : ℝ) ^ 3 - (a : ℝ) ^ 3) * m := by
    have : 0 ≤ (b : ℝ) ^ 3 - (a : ℝ) ^ 3 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hm this]
  nlinarith

/-! ### The pointwise splitting of `cubeInd` -/

/-- Exact prime powers `q^j ∥ n`, `q > P`, `j ≥ 3`, `q^j ≤ p^{1/20}`. -/
def sInd (P : ℝ) (p : ℕ) (n : ℕ) : ℝ :=
  if ∃ q ∈ n.primeFactors, P < q ∧ 3 ≤ n.factorization q ∧
    (q : ℝ) ^ (n.factorization q) ≤ (p : ℝ) ^ ((1 : ℝ) / 20) then 1 else 0

/-- `k³ ∣ n` with `p^{1/100} < k ≤ p^{1/4}`. -/
def L1ind (p : ℕ) (n : ℕ) : ℝ :=
  if ∃ k ∈ range (p + 1), (p : ℝ) ^ ((1 : ℝ) / 100) < k ∧ (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) ∧
    k ^ 3 ∣ n then 1 else 0

/-- `k³ ∣ n` with `k > p^{1/4}`. -/
def L2ind (p : ℕ) (n : ℕ) : ℝ :=
  if ∃ k ∈ range (p + 1), (p : ℝ) ^ ((1 : ℝ) / 4) < k ∧ k ^ 3 ∣ n then 1 else 0

lemma sInd_nonneg (P : ℝ) (p n : ℕ) : 0 ≤ sInd P p n := by unfold sInd; split_ifs <;> norm_num
lemma sInd_le_one (P : ℝ) (p n : ℕ) : sInd P p n ≤ 1 := by unfold sInd; split_ifs <;> norm_num
lemma L1ind_nonneg (p n : ℕ) : 0 ≤ L1ind p n := by unfold L1ind; split_ifs <;> norm_num
lemma L1ind_le_one (p n : ℕ) : L1ind p n ≤ 1 := by unfold L1ind; split_ifs <;> norm_num
lemma L2ind_nonneg (p n : ℕ) : 0 ≤ L2ind p n := by unfold L2ind; split_ifs <;> norm_num
lemma L2ind_le_one (p n : ℕ) : L2ind p n ≤ 1 := by unfold L2ind; split_ifs <;> norm_num

lemma cubeInd_le_split (P : ℝ) {p n : ℕ} (hn0 : n ≠ 0) (hnp : n ≤ p) :
    cubeInd P n ≤ sInd P p n + L1ind p n + L2ind p n := by
  have h0 := sInd_nonneg P p n
  have h1 := L1ind_nonneg p n
  have h2 := L2ind_nonneg p n
  unfold cubeInd
  split_ifs with hc
  swap; · linarith
  obtain ⟨q, hq, hPq, h3⟩ := hc
  set j := n.factorization q
  have hqp := Nat.prime_of_mem_primeFactors hq
  by_cases hs : (q : ℝ) ^ j ≤ (p : ℝ) ^ ((1 : ℝ) / 20)
  · have : sInd P p n = 1 := by
      unfold sInd; rw [if_pos ⟨q, hq, hPq, h3, hs⟩]
    linarith
  · replace hs := not_le.1 hs
    set k := q ^ (j / 3)
    have hk3 : k ^ 3 ∣ n := by
      have : k ^ 3 ∣ q ^ j := by
        rw [← pow_mul]; exact pow_dvd_pow q (by omega)
      exact this.trans (Nat.ordProj_dvd n q)
    have hkn : k ≤ n := by
      have hk0 : 0 < k := pow_pos hqp.pos _
      calc k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hk3
    have hkr : k ∈ range (p + 1) := mem_range.2 (by omega)
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hkbig : (p : ℝ) ^ ((1 : ℝ) / 100) < k := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
      have e1 : ((p : ℝ) ^ ((1 : ℝ) / 100)) ^ 5 = (p : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]; norm_num
      have e2 : (q : ℝ) ^ j ≤ (k : ℝ) ^ 5 := by
        simp only [k]; push_cast
        rw [← pow_mul]
        exact pow_le_pow_right₀ hq1 (by omega)
      refine lt_of_pow_lt_pow_left₀ 5 (Nat.cast_nonneg _) ?_
      rw [e1]; linarith
    by_cases hsmall : (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4)
    · have : L1ind p n = 1 := by
        unfold L1ind; rw [if_pos ⟨k, hkr, hkbig, hsmall, hk3⟩]
      linarith
    · replace hsmall := not_le.1 hsmall
      have : L2ind p n = 1 := by
        unfold L2ind; rw [if_pos ⟨k, hkr, hsmall, hk3⟩]
      linarith

end ChangeAux
end SF
