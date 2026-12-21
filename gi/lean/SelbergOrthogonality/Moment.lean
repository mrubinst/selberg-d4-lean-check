module

public import SelbergOrthogonality.Sparse
public import SelbergOrthogonality.PrimeProfile

@[expose] public section

/-! # A summable majorant on the thin primes -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem abel_compare {f g w : ℕ → ℝ}
    (h : ∀ k, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, g i)
    (hw : ∀ i, 0 ≤ w i) (ha : Antitone w) (n : ℕ) :
    ∑ i ∈ range n, f i * w i ≤ ∑ i ∈ range n, g i * w i := by
  suffices ∀ m : ℕ, (∑ i ∈ range m, (g i - f i)) * w m ≤
      ∑ i ∈ range m, (g i - f i) * w i by
    have he := this n
    have hn : 0 ≤ ∑ i ∈ range n, (g i - f i) := by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h _)
    have ht := (mul_nonneg hn (hw n)).trans he
    simp_rw [sub_mul, sum_sub_distrib] at ht
    exact sub_nonneg.mp ht
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    apply le_trans (mul_le_mul_of_nonneg_left (ha (Nat.le_succ m))
      (by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h _)))
    rw [sum_range_succ, sum_range_succ, add_mul]
    exact add_le_add_left ih _

theorem logpow_antitone (k : ℕ) :
    AntitoneOn (fun x : ℝ => log x ^ k / x) (Set.Ici (exp (k:ℝ))) := by
  have hx {x : ℝ} (hx : x ∈ Set.Ici (exp (k:ℝ))) : 0 < x := (exp_pos _).trans_le hx
  have der {x : ℝ} (h : x ∈ Set.Ici (exp (k:ℝ))) :=
    ((Real.hasDerivAt_log (hx h).ne').pow k).div (hasDerivAt_id' x) (hx h).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    (fun _ h => (der h).continuousAt.continuousWithinAt)
    (fun _ h => (der (interior_subset h)).differentiableAt.differentiableWithinAt)
  intro x h
  have hx' := hx (interior_subset h)
  have hl := (Real.le_log_iff_exp_le hx').mpr (interior_subset h)
  rw [(der (interior_subset h)).deriv]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rw [mul_assoc, inv_mul_cancel₀ hx'.ne', mul_one, mul_one]
  apply sub_nonpos.mpr
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ']
    exact mul_le_mul_of_nonneg_right hl (pow_nonneg ((Nat.cast_nonneg _).trans hl) _)

theorem chosen_moment :
    Summable (fun p : ℕ => (if chosen p then log p ^ 35 else 0) / (p : ℝ)) := by
  let y (p : ℕ) := max (exp 35) (p:ℝ)
  let w (p : ℕ) := log (y p) ^ 35 / y p
  have hy (p : ℕ) : exp 35 ≤ y p := le_max_left _ _
  have hy' (p : ℕ) : 0 < y p := (exp_pos _).trans_le (hy p)
  have hw (p : ℕ) : 0 ≤ w p :=
    div_nonneg (pow_nonneg (log_nonneg ((one_le_exp (by norm_num)).trans (hy p))) _) (hy' p).le
  have ha : Antitone w := by
    intro i j hij
    apply logpow_antitone 35
    · simpa using hy i
    · simpa using hy j
    · exact max_le_max le_rfl (Nat.cast_le.mpr hij)
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (exp 35)
  have heq (p : ℕ) (hp : exp 35 ≤ (p:ℝ)) : w p = log p^35 / (p:ℝ) := by
    simp [w,y,max_eq_right hp]
  have hs : Summable fun p => rate p * w p := by
    have hu : Summable fun p : ℕ => (log p ^ 2)⁻¹ / (p:ℝ) := log_series 2 (by decide)
    refine (hu.of_nonneg_of_le
      (g := fun p : ℕ => if exp 35 ≤ (p:ℝ) then rate p * w p else 0)
      (fun p => by split; exact mul_nonneg (rate_bounds p).1 (hw p); exact le_rfl)
      ?_).congr_atTop ?_
    · intro p
      split
      next h =>
        have hl : 0 < log (y p) := log_pos ((one_lt_exp_iff.mpr (by norm_num)).trans_le (hy p))
        have h' := heq p h
        have h'' : y p = p := max_eq_right h
        rw [h''] at hl
        apply le_trans (mul_le_mul_of_nonneg_right
          (Dyadic.density_le 37 p (by
            have h₁ := (le_log_iff_exp_le ((exp_pos 35).trans_le h)).mpr h
            linarith)) (hw p))
        rw [h']
        exact le_of_eq (by rw [← mul_div_assoc]; congr 1; field_simp)
      next => positivity
    · filter_upwards [hev] with p hp
      exact ite_eq_left hp
  let f (p : ℕ) : ℝ := if chosen p then 1 else 0
  have hsum : Summable fun p => f p * w p :=
    summable_of_sum_range_le (fun p => mul_nonneg (by unfold f; split <;> norm_num) (hw p))
      (fun n => (abel_compare (f := f) (g := rate)
        (Dyadic.total_prefix 37) hw ha n).trans
        (hs.sum_le_tsum _ (fun i _ => mul_nonneg (rate_bounds i).1 (hw i))))
  apply hsum.congr_atTop
  filter_upwards [hev] with p hp
  rw [heq p hp]
  simp [f, ite_mul, ite_div]

end Selberg
