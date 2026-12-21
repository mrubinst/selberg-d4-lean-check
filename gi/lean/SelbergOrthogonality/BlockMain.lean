module

public import SelbergOrthogonality.BlockEstimates

@[expose] public section

/-! # The integral main term in the dyadic prime sum -/

noncomputable section
open Real Filter Finset
namespace Selberg.Dyadic

theorem geometric (k : ℕ) {a : ℝ} (ha : a < 1) :
    Summable (fun j : ℕ => ((2:ℝ)^j)^a * (log (2^j)^k / (2:ℝ)^j)) := by
  have hr : ‖(2:ℝ)^(a-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  apply ((summable_pow_mul_geometric_of_norm_lt_one k hr).mul_right (log 2^k)).congr
  intro j
  rw [← rpow_mul_natCast zero_le_two,mul_comm (a-1),rpow_natCast_mul zero_le_two,
    rpow_sub (by positivity),rpow_one,log_pow,mul_pow]
  ring

theorem geometric' (k : ℕ) :
    Summable (fun j : ℕ => log (2^j)^k / (2:ℝ)^j) := by
  simpa only [rpow_zero,one_mul] using geometric k zero_lt_one

def error (j : ℕ) : ℝ :=
  log (2^j)^40 / (2:ℝ)^j + (3 * ((2:ℝ)^j)^(7/10:ℝ) + 1) * (log (2^j)^39 / (2:ℝ)^j)

theorem error_summable : Summable error := by
  have hs := (geometric' 40).add
    (((geometric 39 (by norm_num : (7/10:ℝ)<1)).mul_left 3).add (geometric' 39))
  apply hs.congr
  intro j
  dsimp [error]
  ring

theorem error_nonneg (j : ℕ) : 0 ≤ error j := by
  have hl := log_nonneg (one_le_pow₀ one_le_two (n := j) : (1:ℝ) ≤ 2^j)
  unfold error
  positivity

def integralMain (j : ℕ) : ℝ :=
  log 2 ^ 40 * (((j:ℝ)+1)^40 - (j:ℝ)^40) / (40 * (j:ℝ)^39)

theorem derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => log t ^ 40 / 40) (log x ^ 39 / x) x := by
  convert ((hasDerivAt_log hx.ne').pow 40).div_const 40 using 1
  norm_num
  ring

theorem weight_step (h : PrimeError) :
    ∀ᶠ j : ℕ in atTop,
      |(weight {p | prescribedPrime p} (2^(j+1)) - weight {p | prescribedPrime p} (2^j)) -
        integralMain j| ≤ error j := by
  have ht : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [eventually_ge_atTop 1,dyadic_top.eventually_ge_atTop (exp 40),
    ht.eventually (prime_integral h)] with j hj hj' hi
  have hA : exp 40 ≤ (↑(2^j:ℕ):ℝ) := by simpa using hj'
  have hB : exp 39 ≤ (↑(2^j:ℕ):ℝ) := (exp_le_exp.mpr (by norm_num)).trans hA
  have hmon (k : ℕ) (h : exp (k:ℝ) ≤ (↑(2^j:ℕ):ℝ)) :
      AntitoneOn (fun x : ℝ => log x ^ k / x) (Set.Ici (↑(2^j:ℕ))) :=
    (logpow_antitone k).mono (Set.Ici_subset_Ici.mpr h)
  have hs := selected_error hj (hmon 40 (by norm_num; simpa using hj')) (by positivity)
  have hp := hi _ (fun x => log x ^ 40 / 40) (hmon 39 (by norm_num; simpa using hB))
    (by exact div_nonneg (pow_nonneg (log_natCast_nonneg _) _) (by positivity))
    (fun _ hx => derivative ((exp_pos _).trans_le (hA.trans hx)))
  simp only [← pow_succ,Nat.cast_pow,Nat.cast_ofNat] at hs hp
  have hh (p : ℕ) : log p * (log p ^ 39 / p) = log p ^ 40 / p := by
    rw [← mul_div_assoc,← pow_succ']
  simp_rw [hh] at hp
  have hm : integralMain j =
      (log (2^(j+1))^40/40 - log (2^j)^40/40) / (j:ℝ)^39 := by
    rw [integralMain,log_pow,log_pow,Nat.cast_add,Nat.cast_one,mul_pow,mul_pow]
    ring
  have hle : (2:ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ one_le_two (by omega)
  have he : weight {p | prescribedPrime p} (2^(j+1)) - weight {p | prescribedPrime p} (2^j) =
      ∑ p ∈ window (2^j) (2^(j+1)), if prescribedPrime p then log p ^ 40 / (p:ℝ) else 0 := by
    rw [sum_window _ hle]
    unfold weight
    congr 1 <;> apply sum_congr rfl <;> intro p _ <;> by_cases hu : prescribedPrime p <;> simp [hu]
  rw [he,hm,error]
  apply (abs_sub_le _ _ _).trans
  refine add_le_add hs ?_
  rw [← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)^39)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ (Nat.one_le_cast.mpr hj))).trans hp

end Selberg.Dyadic
