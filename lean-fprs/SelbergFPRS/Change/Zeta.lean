import SelbergFPRS.Change.Basic

/-!
# Change module: the numerical constants `ζ(4κ) - 1 < 0.083` and `ζ(4) - 1 = π⁴/90 - 1`

`k^{-4κ} = k^{-4} k^{1/125}`. For `k ≤ 2^j` we use `k^{1/125} ≤ r^j` with `r = 1.00557`
(`r^{125} ≥ 2`), on the dyadic blocks up to `16`; for `k ≥ 16`, `k^{1/125} ≤ (r^4/16) k`, and the
tail `∑_{k ≥ 17} k^{-3} ≤ 1/544` telescopes. Numerically the bound is `0.08296… < 0.083`.
-/

noncomputable section
open Real Finset

namespace SF
namespace ChangeAux

/-- `r = 1.00557`, with `r^{125} ≥ 2`. -/
def rr : ℝ := 100557 / 100000

lemma rr_pos : 0 < rr := by unfold rr; norm_num

lemma rr_pow : (2 : ℝ) ≤ rr ^ 125 := by unfold rr; norm_num

lemma xw_pow4 (k : ℕ) (hk : 1 ≤ k) : xw k ^ 4 = (k : ℝ) ^ ((1 : ℝ) / 125) / (k : ℝ) ^ 4 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold xw
  rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le,
    show -κ * ((4 : ℕ) : ℝ) = 1 / 125 - ((4 : ℕ) : ℝ) by unfold κ; norm_num,
    Real.rpow_sub hk0, Real.rpow_natCast]

lemma rpow125_le (k j : ℕ) (hkj : k ≤ 2 ^ j) : (k : ℝ) ^ ((1 : ℝ) / 125) ≤ rr ^ j := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hk0 _) (pow_nonneg rr_pos.le _)
    (by norm_num : (125 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 125)), ← Real.rpow_mul hk0]
  norm_num
  calc (k : ℝ) ≤ 2 ^ j := by exact_mod_cast hkj
    _ ≤ (rr ^ 125) ^ j := pow_le_pow_left₀ (by norm_num) rr_pow j
    _ = (rr ^ j) ^ 125 := by ring

lemma term_le (k j : ℕ) (hk : 1 ≤ k) (hkj : k ≤ 2 ^ j) : xw k ^ 4 ≤ rr ^ j / (k : ℝ) ^ 4 := by
  rw [xw_pow4 k hk]
  exact div_le_div_of_nonneg_right (rpow125_le k j hkj) (by positivity)

lemma rpow125_le_lin (k : ℕ) (hk : 16 ≤ k) : (k : ℝ) ^ ((1 : ℝ) / 125) ≤ rr ^ 4 / 16 * k := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hk0 _) (by have := rr_pos; positivity)
    (by norm_num : (125 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast ((k : ℝ) ^ ((1 : ℝ) / 125)), ← Real.rpow_mul hk0]
  norm_num
  have h16 : (16 : ℝ) ^ 124 ≤ (k : ℝ) ^ 124 := pow_le_pow_left₀ (by norm_num) hk16 124
  have ha : (1 : ℝ) ≤ (rr ^ 4 / 16) ^ 125 * 16 ^ 124 := by
    have e : (rr ^ 4 / 16) ^ 125 * 16 ^ 124 = (rr ^ 125) ^ 4 / 16 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num) rr_pow 4
    norm_num at this ⊢
    try linarith
  have hpos : 0 ≤ (rr ^ 4 / 16) ^ 125 := by have := rr_pos; positivity
  calc (k : ℝ) = (k : ℝ) * 1 := by ring
    _ ≤ (k : ℝ) * ((rr ^ 4 / 16) ^ 125 * 16 ^ 124) := mul_le_mul_of_nonneg_left ha hk0
    _ ≤ (k : ℝ) * ((rr ^ 4 / 16) ^ 125 * (k : ℝ) ^ 124) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h16 hpos) hk0
    _ = (rr ^ 4 / 16 * (k : ℝ)) ^ 125 := by ring

lemma tail_term_le (k : ℕ) (hk : 16 ≤ k) : xw k ^ 4 ≤ rr ^ 4 / 16 * (1 / (k : ℝ) ^ 3) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [xw_pow4 k (by omega)]
  calc (k : ℝ) ^ ((1 : ℝ) / 125) / (k : ℝ) ^ 4 ≤ (rr ^ 4 / 16 * k) / (k : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right (rpow125_le_lin k hk) (by positivity)
    _ = rr ^ 4 / 16 * (1 / (k : ℝ) ^ 3) := by field_simp

lemma tail_cube (n : ℕ) :
    ∑ k ∈ Ico 17 (17 + n), 1 / (k : ℝ) ^ 3 ≤
      (1 : ℝ) / 544 - 1 / (2 * (16 + (n : ℝ)) * (17 + (n : ℝ))) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show 17 + (n + 1) = (17 + n) + 1 by ring, sum_Ico_succ_top (by omega)]
    push_cast at ih ⊢
    set x : ℝ := 17 + n with hx
    have hx17 : (17 : ℝ) ≤ x := by rw [hx]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have e1 : (16 : ℝ) + n = x - 1 := by rw [hx]; ring
    have e2 : (16 : ℝ) + (n + 1) = x := by rw [hx]; ring
    have e3 : (17 : ℝ) + (n + 1) = x + 1 := by rw [hx]; ring
    rw [e1] at ih
    rw [e2, e3]
    have key : 1 / x ^ 3 ≤ 1 / (2 * (x - 1) * x) - 1 / (2 * x * (x + 1)) := by
      have h1 : x - 1 ≠ 0 := by intro h; linarith
      have h2 : x ≠ 0 := by intro h; linarith
      have h3 : x + 1 ≠ 0 := by intro h; linarith
      have e : 1 / (2 * (x - 1) * x) - 1 / (2 * x * (x + 1)) = 1 / ((x - 1) * x * (x + 1)) := by
        field_simp; ring
      rw [e]
      have hp : 0 < x - 1 := by linarith
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma tail_sum (M : ℕ) : ∑ k ∈ Ico 17 M, 1 / (k : ℝ) ^ 3 ≤ 1 / 544 := by
  rcases le_or_gt M 17 with h | h
  · rw [Ico_eq_empty (by omega)]; norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, M = 17 + n := ⟨M - 17, by omega⟩
    refine (tail_cube n).trans ?_
    have : 0 ≤ 1 / (2 * (16 + (n : ℝ)) * (17 + n)) := by positivity
    linarith

/-- The dyadic block index used for `2 ≤ k ≤ 16`. -/
def jb (k : ℕ) : ℕ := if k ≤ 2 then 1 else if k ≤ 4 then 2 else if k ≤ 8 then 3 else 4

lemma le_two_pow_jb (k : ℕ) (hk : k ≤ 16) : k ≤ 2 ^ jb k := by
  unfold jb; split_ifs <;> norm_num <;> omega

/-- `∑_{k ≥ 2} k^{-4κ} = ζ(4κ) - 1 ≤ 0.083` (partial sums; `xw k ^ 4 = k^{-4κ}`). -/
lemma zeta4k_partial (M : ℕ) : ∑ k ∈ Ico 2 M, xw k ^ 4 ≤ 83 / 1000 := by
  have hnn : ∀ k, 0 ≤ xw k ^ 4 := fun k => pow_nonneg (xw_nonneg k) 4
  calc ∑ k ∈ Ico 2 M, xw k ^ 4 ≤ ∑ k ∈ Ico 2 (max M 17), xw k ^ 4 :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (le_max_left _ _))
          (fun k _ _ => hnn k)
    _ = ∑ k ∈ Ico 2 17, xw k ^ 4 + ∑ k ∈ Ico 17 (max M 17), xw k ^ 4 :=
        (sum_Ico_consecutive _ (by norm_num) (le_max_right _ _)).symm
    _ ≤ ∑ k ∈ Ico 2 17, rr ^ jb k / (k : ℝ) ^ 4 +
          ∑ k ∈ Ico 17 (max M 17), rr ^ 4 / 16 * (1 / (k : ℝ) ^ 3) := by
        gcongr with k hk k hk
        · have := mem_Ico.1 hk
          exact term_le k (jb k) (by omega) (le_two_pow_jb k (by omega))
        · exact tail_term_le k (by have := mem_Ico.1 hk; omega)
    _ ≤ ∑ k ∈ Ico 2 17, rr ^ jb k / (k : ℝ) ^ 4 + rr ^ 4 / 16 * (1 / 544) := by
        rw [← mul_sum]
        have ht := tail_sum (max M 17)
        have hr : 0 ≤ rr ^ 4 / 16 := by have := rr_pos; positivity
        nlinarith
    _ ≤ 83 / 1000 := by
        simp only [sum_Ico_eq_sum_range, sum_range_succ, sum_range_zero, jb]
        norm_num [rr]

/-- `∑_{k ≥ 2} k^{-4} = π⁴/90 - 1` (partial sums). -/
lemma zeta4_partial (M : ℕ) : ∑ k ∈ Ico 2 M, 1 / (k : ℝ) ^ 4 ≤ π ^ 4 / 90 - 1 := by
  have h := sum_le_hasSum (insert 1 (Ico 2 M)) (fun i _ => by positivity) hasSum_zeta_four
  rw [sum_insert (by simp)] at h
  norm_num at h
  simp only [one_div] at h ⊢
  linarith

end ChangeAux
end SF
