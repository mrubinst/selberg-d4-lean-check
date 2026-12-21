module

public import SelbergOrthogonality.DyadicWeight

@[expose] public section

/-! # A harmonic prime sum for the coefficients in Corollary 3.5 -/

noncomputable section
open Real Filter Finset
namespace Selberg.Dyadic

def harmonic (x : ℝ) := ∑ p ∈ primesTo x, if prescribedPrime p then (band p:ℝ)^39 / p else 0

theorem harmonic_mono : Monotone harmonic := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg (primesTo_mono h)
  intro p _ _
  split <;> positivity

def harmonicError (j : ℕ) :=
  (j:ℝ)^39 * (1 / (2:ℝ)^j) + (3 * ((2:ℝ)^j)^(7/10:ℝ) + 1) * (1 / (2:ℝ)^j)

theorem harmonicError_summable : Summable harmonicError := by
  have hr : ‖(2:ℝ)⁻¹‖ < 1 := by norm_num
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 39 hr).add
    (((geometric 0 (by norm_num : (7/10:ℝ)<1)).mul_left 3).add (geometric' 0))
  apply hs.congr
  intro j
  dsimp [harmonicError]
  rw [inv_pow]
  ring

theorem harmonic_step (h : PrimeError) :
    ∀ᶠ j : ℕ in atTop,
      |(harmonic (2^(j+1)) - harmonic (2^j)) - (log (log (2^(j+1))) - log (log (2^j)))|
        ≤ harmonicError j := by
  have ht : Tendsto (fun j : ℕ => (2:ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [eventually_ge_atTop 1,dyadic_top.eventually_ge_atTop (exp 1),
    ht.eventually (prime_integral h)] with j hj hj' hi
  have hA : exp 1 ≤ (↑(2^j:ℕ):ℝ) := by simpa using hj'
  have hA' : (1:ℝ) < (↑(2^j:ℕ):ℝ) := lt_of_lt_of_le (one_lt_exp_iff.mpr zero_lt_one) hA
  have hm : AntitoneOn (fun x : ℝ => 1/x) (Set.Ici (↑(2^j:ℕ))) :=
    fun _ hx _ _ hxy => one_div_le_one_div_of_le ((zero_lt_one.trans hA').trans_le hx) hxy
  have hs := selected_error hj hm (by positivity)
  let w (x : ℝ) := 1 / (x*log x)
  have hw : AntitoneOn w (Set.Ici (↑(2^j:ℕ))) := by
    intro x hx y hy hxy
    have hx' := hA'.trans_le hx
    have hx0 := zero_lt_one.trans hx'
    have hl := log_pos hx'
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hxy (log_le_log hx0 hxy) hl.le (hx0.le.trans hxy))
  have hd (x : ℝ) (hx : (↑(2^j:ℕ):ℝ) ≤ x) :
      HasDerivAt (fun x => log (log x)) (w x) x := by
    have hx' := hA'.trans_le hx
    have he := (hasDerivAt_log (log_pos hx').ne').comp x
      (hasDerivAt_log (zero_lt_one.trans hx').ne')
    simpa only [Function.comp_def,w,one_div,mul_inv_rev] using he
  have hp := hi w _ hw (one_div_nonneg.mpr (mul_nonneg (by positivity) (log_natCast_nonneg _))) hd
  simp only [← pow_succ,Nat.cast_pow,Nat.cast_ofNat] at hs hp
  have hle : (2:ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ one_le_two (by omega)
  have hb (p : ℕ) (hp : p ∈ window (2^j) (2^(j+1))) : band p = j :=
    band_window (n := 2^(j+1)) hj le_rfl (by simpa using hp)
  have h₁ : harmonic (2^(j+1)) - harmonic (2^j) =
      (j:ℝ)^39 * (∑ p ∈ window (2^j) (2^(j+1)), if prescribedPrime p then 1/(p:ℝ) else 0) := by
    unfold harmonic
    rw [← sum_window _ hle,mul_sum]
    refine sum_congr rfl (fun p hp => ?_)
    by_cases ht : prescribedPrime p <;> simp [ht,hb p hp,div_eq_mul_inv]
  have h₂ : (∑ p ∈ window (2^j) (2^(j+1)), log p * w p) =
      ∑ p ∈ window (2^j) (2^(j+1)), 1 / (p:ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    have hl := log_pos (show (1:ℝ) < p by exact_mod_cast (mem_window.mp hp).1.one_lt)
    unfold w
    field_simp
  rw [h₂] at hp
  rw [h₁,harmonicError]
  apply (abs_sub_le _ _ _).trans
  apply add_le_add _ (hp.trans (mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^j)
      (le_mul_of_one_le_right (by positivity)
        ((le_log_iff_exp_le (by positivity)).mpr hj'))) (by positivity)))
  have hj0 : 0 < (j:ℝ) := by positivity
  have hs' := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (j:ℝ)^39)
  rwa [← abs_of_pos (by positivity : 0 < (j:ℝ)^39),← abs_mul,
    abs_of_pos (by positivity : 0 < (j:ℝ)^39),mul_sub,mul_div_cancel₀ _ (by positivity)] at hs'

theorem harmonic_asymptotic (h : PrimeError) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |harmonic x - log (log x)| ≤ C := by
  apply shape_loglog.bounded_error harmonic_mono
  apply Summable.of_norm_bounded_eventually_nat harmonicError_summable
  simpa only [Real.norm_eq_abs] using harmonic_step h

end Selberg.Dyadic
