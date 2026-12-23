import SelbergFPRS.Change.Majorant
import SelbergFPRS.Change.Zeta

/-!
# Change module: weighted sums of the special terms

* `T1_wsum`: `∑_n T₁(n) n^{-κ} ≤ (ζ(4κ) - 1) ∑_q |d_q| q^{-κ}` — the first term of (7.17);
* `fourth_wsum`: the fourth powers `n ≥ Y` have weighted mass `≤ Y^{-1/4} Z₃` (end of the proof
  of Proposition 8.3).
-/

noncomputable section
open Real Finset
open scoped Classical

namespace SF
namespace ChangeAux

lemma wt_fourth_mul (k q : ℕ) : ((k ^ 4 * q : ℕ) : ℝ) ^ (-κ) = xw k ^ 4 * xw q := by
  unfold xw
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 2; push_cast; ring

/-- The first term of (7.17). -/
lemma T1_wsum (Y : ℕ) (d : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ range M, T1 Y d n * (n : ℝ) ^ (-κ) ≤ 83 / 1000 * ∑ q ∈ range M, |d q| * xw q := by
  have hF0 : ∀ n k q : ℕ, 0 ≤ (if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0) *
      (n : ℝ) ^ (-κ) := fun n k q =>
    mul_nonneg (by split_ifs <;> simp) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc ∑ n ∈ range M, T1 Y d n * (n : ℝ) ^ (-κ)
      = ∑ n ∈ range M, ∑ k ∈ Icc 2 n, ∑ q ∈ range (n + 1),
          (if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0) * (n : ℝ) ^ (-κ) := by
        refine sum_congr rfl fun n _ => ?_
        rw [T1, sum_mul]; refine sum_congr rfl fun k _ => ?_; rw [sum_mul]
    _ ≤ ∑ n ∈ range M, ∑ k ∈ Ico 2 M, ∑ q ∈ range M,
          (if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0) * (n : ℝ) ^ (-κ) := by
        refine sum_le_sum fun n hn => ?_
        have hnM := mem_range.1 hn
        calc _ ≤ ∑ k ∈ Icc 2 n, ∑ q ∈ range M,
              (if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0) * (n : ℝ) ^ (-κ) :=
              sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg
                (range_subset_range.2 (by omega)) (fun q _ _ => hF0 n k q)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun k hk => by
                obtain ⟨h1, h2⟩ := mem_Icc.1 hk; exact mem_Ico.2 ⟨h1, by omega⟩)
                (fun k _ _ => sum_nonneg fun q _ => hF0 n k q)
    _ = ∑ k ∈ Ico 2 M, ∑ q ∈ range M, ∑ n ∈ range M,
          (if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0) * (n : ℝ) ^ (-κ) := by
        rw [sum_comm]; refine sum_congr rfl fun k _ => ?_; rw [sum_comm]
    _ ≤ ∑ k ∈ Ico 2 M, ∑ q ∈ range M, xw k ^ 4 * (|d q| * xw q) := by
        refine sum_le_sum fun k _ => sum_le_sum fun q _ => ?_
        have : ∀ n ∈ range M, (if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0) *
            (n : ℝ) ^ (-κ) = if n = k ^ 4 * q then
              (if q.Prime ∧ Y < q then |d q| else 0) * ((k ^ 4 * q : ℕ) : ℝ) ^ (-κ) else 0 := by
          intro n _
          by_cases h : n = k ^ 4 * q
          · subst h; simp
          · simp [h]
        rw [sum_congr rfl this, sum_ite_eq']
        have hx := xw_nonneg q
        have hk := pow_nonneg (xw_nonneg k) 4
        split_ifs with h1 h2
        · rw [wt_fourth_mul]; nlinarith [abs_nonneg (d q)]
        · simp only [zero_mul]; positivity
        · positivity
    _ = (∑ k ∈ Ico 2 M, xw k ^ 4) * ∑ q ∈ range M, |d q| * xw q := by
        rw [sum_mul_sum]
    _ ≤ 83 / 1000 * ∑ q ∈ range M, |d q| * xw q :=
        mul_le_mul_of_nonneg_right (zeta4k_partial M)
          (sum_nonneg fun q _ => mul_nonneg (abs_nonneg _) (xw_nonneg q))

lemma summable_Z3 : Summable (fun k : ℕ => (k : ℝ) ^ (-(4 * κ - 1))) :=
  Real.summable_nat_rpow.mpr (by unfold κ; norm_num)

/-- `Z₃ = ∑ k^{-(4κ-1)}`. -/
def Z3 : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-(4 * κ - 1))

lemma Z3_nonneg : 0 ≤ Z3 := tsum_nonneg fun k => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Fourth powers above `Y`: weighted mass `≤ Y^{-1/4} Z₃`. -/
lemma fourth_wsum (Y : ℕ) (hY : 0 < Y) (M : ℕ) :
    ∑ n ∈ range M, (if (Y : ℝ) ≤ n then fourthInd n * (n : ℝ) ^ (-κ) else 0) ≤
      (Y : ℝ) ^ (-(1 / 4 : ℝ)) * Z3 := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  set h : ℕ → ℝ := fun n => (n : ℝ) ^ (-(κ - 1 / 4))
  have hh0 : ∀ n : ℕ, 0 ≤ h n := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpt : ∀ n : ℕ, (if (Y : ℝ) ≤ n then fourthInd n * (n : ℝ) ^ (-κ) else 0) ≤
      (Y : ℝ) ^ (-(1 / 4 : ℝ)) * (fourthInd n * h n) := by
    intro n
    have hf0 := fourthInd_nonneg n
    split_ifs with hn
    · have hn0 : (0 : ℝ) < n := hY0.trans_le hn
      have e : (n : ℝ) ^ (-κ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * h n := by
        simp only [h]; rw [← Real.rpow_add hn0]; congr 1; ring
      have h1 : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (Y : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hY0 hn (by norm_num)
      rw [e]
      have := hh0 n
      have : 0 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hn0.le _
      nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hf0 (hh0 n))]
    · have := hh0 n; have : 0 ≤ (Y : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hY0.le _
      positivity
  refine (sum_le_sum fun n _ => hpt n).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hY0.le _)
  -- reindex the fourth powers
  have hsub : (range M).filter (fun n => fourthInd n ≠ 0) ⊆
      ((range M).filter (fun k => k ^ 4 < M)).image (fun k => k ^ 4) := by
    intro n hn
    obtain ⟨hnM, hn4⟩ := mem_filter.1 hn
    have : ∃ k ∈ range (n + 1), k ^ 4 = n := by
      by_contra hc; exact hn4 (by unfold fourthInd; rw [if_neg hc])
    obtain ⟨k, hk, rfl⟩ := this
    refine mem_image.2 ⟨k, mem_filter.2 ⟨mem_range.2 ?_, mem_range.1 hnM⟩, rfl⟩
    have := mem_range.1 hnM
    calc k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      _ < M := this
  have hne : ∀ n ∈ range M, fourthInd n * h n ≠ 0 → fourthInd n ≠ 0 :=
    fun n _ h' h0 => h' (by rw [h0, zero_mul])
  calc ∑ n ∈ range M, fourthInd n * h n
      = ∑ n ∈ (range M).filter (fun n => fourthInd n ≠ 0), fourthInd n * h n :=
        (sum_filter_of_ne hne).symm
    _ ≤ ∑ n ∈ (range M).filter (fun n => fourthInd n ≠ 0), h n :=
        sum_le_sum fun n _ => by
          have := fourthInd_le_one n; have := fourthInd_nonneg n; nlinarith [hh0 n]
    _ ≤ ∑ n ∈ ((range M).filter (fun k => k ^ 4 < M)).image (fun k => k ^ 4), h n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hh0 i)
    _ = ∑ k ∈ (range M).filter (fun k => k ^ 4 < M), h (k ^ 4) :=
        sum_image fun a _ b _ hab => Nat.pow_left_injective (by norm_num) hab
    _ ≤ ∑ k ∈ range M, (k : ℝ) ^ (-(4 * κ - 1)) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _) |>.trans' (sum_le_sum fun k _ => le_of_eq ?_)
        simp only [h]; push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring
    _ ≤ Z3 := summable_Z3.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

end ChangeAux
end SF
