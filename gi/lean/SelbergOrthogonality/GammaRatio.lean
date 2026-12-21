module

public import SelbergOrthogonality.Vertical

@[expose] public section

/-! # Bounds for ratios of gamma factors from the beta integral -/

noncomputable section
open Real Filter Finset MeasureTheory
open Complex (Gamma)
namespace Selberg

/-- Positive shifts give a uniform bound by taking absolute values in Euler's integral. -/
theorem gamma_beta {z : ℂ} {b : ℝ} (hz : 0 < z.re) (hb : 0 < b) (a : ℝ) :
    Upper (fun t => Gamma (vertical z a t) * (Gamma (vertical (z+b) a t))⁻¹) 0 := by
  let M := ∫ x : ℝ in (0:ℝ)..1, x ^ (z.re-1) * ‖(1 - (x:ℂ)) ^ ((b:ℂ) - 1)‖
  have hg : 0 < ‖Gamma (b:ℂ)‖ := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simpa))
  refine ⟨(|M|+1)/‖Gamma (b:ℂ)‖,by positivity,fun t => ?_⟩
  have hi : ‖Complex.betaIntegral (vertical z a t) b‖ ≤ M := by
    unfold Complex.betaIntegral M
    apply le_trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (show 0 < x from hx.1),Complex.sub_re,vertical_re,Complex.one_re]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa) (by simpa),
    show vertical z a t + b = vertical (z+b) a t by unfold vertical; ring,
    div_eq_mul_inv,mul_right_comm,norm_mul] at hi
  rw [rpow_zero,mul_one,le_div_iff₀ hg]
  exact hi.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

def rising (z : ℂ) (a : ℝ) (N : ℕ) (t : ℝ) :=
  ∏ i ∈ range N, vertical (z+i) a t

theorem inverse_gamma_shift (z : ℂ) (a : ℝ) (N : ℕ) (t : ℝ) :
    (Gamma (vertical z a t))⁻¹ =
      rising z a N t * (Gamma (vertical (z+N) a t))⁻¹ := by
  induction N with
  | zero => simp [rising]
  | succ n ih =>
    rw [ih, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one, ← mul_assoc]
    rw [show vertical (z+n) a t + 1 = vertical (z+↑(n+1:ℕ)) a t by
      unfold vertical; push_cast; ring]
    simp only [rising,prod_range_succ]

theorem rising_upper (z : ℂ) (a : ℝ) (N : ℕ) : Upper (rising z a N) N := by
  unfold rising
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using!
    (Upper.prod (range N) (F := fun i => vertical (z+i) a) (a := fun _ => 1)
      (fun i _ => vertical_upper (z+i) a))

theorem rising_lower (z : ℂ) {a : ℝ} (ha : 0 < a) (N : ℕ) : Lower (rising z a N) N := by
  unfold rising
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using!
    (Lower.prod (range N) (F := fun i => vertical (z+i) a) (a := fun _ => 1)
      (fun i _ => vertical_lower (z+i) ha))

def gammaRatio (z : ℂ) (a b t : ℝ) :=
  Gamma (vertical (z+b) a t) * (Gamma (vertical z a t))⁻¹

theorem gamma_upper {z : ℂ} {b : ℝ} (hz : 0 < z.re + b) (hb : 0 ≤ b) (a : ℝ) :
    Upper (gammaRatio z a b) (b+1) := by
  let N := ⌊b⌋₊ + 1
  have hN : b < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one b
  have hc := gamma_beta (z := z+b) (by simpa) (sub_pos.mpr hN) a
  rw [show z + b + ↑((N:ℝ) - b) = z + N by push_cast; ring] at hc
  have he : gammaRatio z a b = fun t =>
      Gamma (vertical (z+b) a t) * (Gamma (vertical (z+N) a t))⁻¹ * rising z a N t := by
    funext t
    rw [gammaRatio,inverse_gamma_shift z a N t]
    ring
  rw [he]
  exact (hc.mul (rising_upper z a N)).mono (by simp [N,Nat.floor_le hb])

theorem gamma_lower {z : ℂ} {a b : ℝ} (hz : 2 < z.re + b) (hb : 1 ≤ b) (ha : 0 < a) :
    Lower (gammaRatio z a b) (b-2) := by
  let N := ⌊b-1⌋₊
  have hN : (N:ℝ) ≤ b-1 := Nat.floor_le (by linarith)
  have hN' : b-1 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hpos : 0 < (z+N).re := by simp; linarith
  have hc := gamma_beta hpos (show 0 < b - N by linarith) a
  rw [show z + N + ↑(b - N) = z + b by push_cast; ring] at hc
  obtain ⟨C,hC,hc⟩ := hc
  obtain ⟨D,hD,he⟩ := rising_lower z ha N
  refine ⟨D*C,by positivity,?_⟩
  filter_upwards [he] with t ht
  have hw := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < (vertical (z+b) a t).re by simp; linarith)
  have hv := Complex.Gamma_ne_zero_of_re_pos
    (show 0 < (vertical (z+N) a t).re by rwa [vertical_re])
  have hs : rising z a N t = Gamma (vertical (z+N) a t) *
      (Gamma (vertical (z+b) a t))⁻¹ * gammaRatio z a b t := by
    rw [gammaRatio,inverse_gamma_shift z a N t]
    field_simp
  rw [hs,norm_mul] at ht
  apply (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _))
    (show b-2 ≤ (N:ℝ) by linarith)).trans
  apply ht.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using hc t

end Selberg
