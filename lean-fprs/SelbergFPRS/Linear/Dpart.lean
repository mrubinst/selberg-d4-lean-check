import SelbergFPRS.Linear.Basic

/-!
# Linear module, part 3: the replacement `D g` of a density, (8.14)

`(Dg)(p) = ∫_{x>0} g(x) D_x({p}) dx`. If `|g(x)| ≤ S x^{κ-1}` then `|(Dg)(p)| ≤ 505000 S`, and
`∑_p |(Dg)(p)| p^{-κ} ≤ (101/99) ∫ x^{-κ} |g(x)| dx`.
-/

noncomputable section
open Real Filter MeasureTheory Set

namespace SF.Lin

variable {Y : ℕ} {CK : ℝ}

theorem Dw_of_lt {x : ℝ} (hx : x < Y) (p : ℕ) : Dw Y x p = 0 := by
  unfold Dw; rw [if_pos hx]

theorem Dw_supp (hG : Good Y CK) {x : ℝ} {p : ℕ} (h : Dw Y x p ≠ 0) :
    (Y : ℝ) ≤ x ∧ p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 101 * hl x := by
  have hx : (Y : ℝ) ≤ x := by
    by_contra hx; exact h (Dw_of_lt (not_le.mp hx) p)
  obtain ⟨-, -, -, h4, -⟩ := hG.dw x hx
  obtain ⟨a, b, c⟩ := h4 p h
  exact ⟨hx, a, b, c⟩

theorem Dw_zero_right (hG : Good Y CK) (x : ℝ) : Dw Y x 0 = 0 := by
  by_contra h; exact Nat.not_prime_zero (Dw_supp hG h).2.1

theorem hl_cases (x : ℝ) : hl x = x ^ θ₁ ∨ hl x = x ^ θ₂ := by
  unfold hl thE; split_ifs <;> simp

/-- `log p · p^{κ-1} ≤ 500`. -/
theorem log_mul_rpow_le {p : ℝ} (hp : 0 < p) : Real.log p * p ^ (κ - 1) ≤ 500 := by
  have h := Real.log_le_rpow_div hp.le (by norm_num : (0 : ℝ) < 1 / 500)
  have e : p ^ ((1 : ℝ) / 500) * p ^ (κ - 1) = 1 := by
    rw [← rpow_add hp]; norm_num [κ]
  have hpos : 0 ≤ p ^ (κ - 1) := rpow_nonneg hp.le _
  calc Real.log p * p ^ (κ - 1) ≤ p ^ ((1 : ℝ) / 500) / (1 / 500) * p ^ (κ - 1) :=
        mul_le_mul_of_nonneg_right h hpos
    _ = 500 * (p ^ ((1 : ℝ) / 500) * p ^ (κ - 1)) := by ring
    _ = 500 := by rw [e, mul_one]

/-- For `x ≥ p/2` and `-1 ≤ a ≤ 0`: `x^a ≤ 2 p^a`. -/
theorem half_rpow {p x a : ℝ} (hp : 0 < p) (hx : p / 2 ≤ x) (ha0 : a ≤ 0) (ha1 : -1 ≤ a) :
    x ^ a ≤ 2 * p ^ a := by
  have h1 : x ^ a ≤ (p / 2) ^ a := rpow_le_rpow_of_nonpos (by positivity) hx ha0
  have h2 : (p / 2) ^ a = p ^ a * (2 : ℝ) ^ (-a) := by
    rw [div_rpow hp.le (by norm_num), rpow_neg (by norm_num), div_eq_mul_inv]
  have h3 : (2 : ℝ) ^ (-a) ≤ 2 := by
    calc (2 : ℝ) ^ (-a) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have h4 : 0 ≤ p ^ a := rpow_nonneg hp.le _
  calc x ^ a ≤ p ^ a * (2 : ℝ) ^ (-a) := h1.trans (le_of_eq h2)
    _ ≤ p ^ a * 2 := mul_le_mul_of_nonneg_left h3 h4
    _ = 2 * p ^ a := mul_comm _ _

/-- The majorant: indicators of the two possible intervals (4.10) of `x` contributing to `p`. -/
def Phi (p : ℕ) (x : ℝ) : ℝ :=
  indicator (Icc ((p : ℝ) - 101 * (p : ℝ) ^ θ₁) p) (fun _ => (p : ℝ) ^ (-θ₁)) x +
    indicator (Icc ((p : ℝ) - 101 * (p : ℝ) ^ θ₂) p) (fun _ => (p : ℝ) ^ (-θ₂)) x

theorem ind_nonneg (a b c : ℝ) (hc : 0 ≤ c) (x : ℝ) : 0 ≤ indicator (Icc a b) (fun _ => c) x :=
  indicator_nonneg (fun _ _ => hc) x

theorem Phi_nonneg (p : ℕ) (x : ℝ) : 0 ≤ Phi p x :=
  add_nonneg (ind_nonneg _ _ _ (rpow_nonneg (Nat.cast_nonneg _) _) x)
    (ind_nonneg _ _ _ (rpow_nonneg (Nat.cast_nonneg _) _) x)

theorem ind_integrable (a b c : ℝ) : Integrable (indicator (Icc a b) (fun _ => c)) :=
  (integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc

theorem Phi_integrable (p : ℕ) : Integrable (Phi p) :=
  (ind_integrable _ _ _).add (ind_integrable _ _ _)

theorem ind_integral (p : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, indicator (Icc ((p : ℝ) - 101 * (p : ℝ) ^ θ) p) (fun _ => (p : ℝ) ^ (-θ)) x ≤ 101 := by
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [Real.zero_rpow (neg_ne_zero.mpr hθ.ne')]
  · have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hθp : 0 < (p : ℝ) ^ θ := rpow_pos_of_pos hp' _
    rw [Real.volume_real_Icc_of_le (by linarith), rpow_neg hp'.le]
    rw [show ((p : ℝ) - ((p : ℝ) - 101 * (p : ℝ) ^ θ)) * ((p : ℝ) ^ θ)⁻¹ = 101 by
      field_simp; ring]

theorem Phi_integral (p : ℕ) : ∫ x, Phi p x ≤ 202 := by
  unfold Phi
  rw [integral_add (ind_integrable _ _ _) (ind_integrable _ _ _)]
  have h1 := ind_integral p (θ := θ₁) (by norm_num [θ₁])
  have h2 := ind_integral p (θ := θ₂) (by norm_num [θ₂])
  linarith

/-- The pointwise estimate behind (8.14), for one interval type `θ = θ(x)`. -/
theorem Dw_pt_aux (hG : Good Y CK) {g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hg : ∀ x, 0 < x → |g x| ≤ S * x ^ (κ - 1)) {p : ℕ} {x : ℝ} (hx : 0 < x)
    (h : Dw Y x p ≠ 0) {θ : ℝ} (hθ : hl x = x ^ θ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ∈ Icc ((p : ℝ) - 101 * (p : ℝ) ^ θ) p ∧ |g x * Dw Y x p| ≤ 2500 * S * (p : ℝ) ^ (-θ) := by
  obtain ⟨hYx, -, hxp, hpx⟩ := Dw_supp hG h
  obtain ⟨-, -, h101, -, -, -, -, hw, -⟩ := hG.dw x hYx
  have hp0 : (0 : ℝ) < p := hx.trans hxp
  have hx2 : (p : ℝ) / 2 ≤ x := by linarith
  have hlpos : 0 < hl x := by rw [hθ]; exact rpow_pos_of_pos hx _
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hG.one_le) hYx
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog : Real.log x ≤ Real.log p := Real.log_le_log hx hxp.le
  refine ⟨⟨?_, hxp.le⟩, ?_⟩
  · have := rpow_le_rpow hx.le hxp.le hθ0
    rw [hθ] at hpx; linarith
  have hg1 : |g x| ≤ S * (2 * (p : ℝ) ^ (κ - 1)) :=
    (hg x hx).trans (mul_le_mul_of_nonneg_left
      (half_rpow hp0 hx2 (by norm_num [κ]) (by norm_num [κ])) hS)
  have hinv : 1 / hl x ≤ 2 * (p : ℝ) ^ (-θ) := by
    rw [hθ, one_div, ← rpow_neg hx.le]
    exact half_rpow hp0 hx2 (by linarith) (by linarith)
  have hD : |Dw Y x p| ≤ 10000 / 9801 * Real.log p * (2 * (p : ℝ) ^ (-θ)) := by
    calc |Dw Y x p| ≤ 100 / 99 * Real.log x / (99 / 100 * hl x) := hw p
      _ = 10000 / 9801 * Real.log x * (1 / hl x) := by field_simp; ring
      _ ≤ 10000 / 9801 * Real.log p * (2 * (p : ℝ) ^ (-θ)) := by
          have : 0 ≤ 1 / hl x := by positivity
          gcongr
  have hl500 := log_mul_rpow_le hp0
  have hpθ : 0 ≤ (p : ℝ) ^ (-θ) := rpow_nonneg hp0.le _
  calc |g x * Dw Y x p| = |g x| * |Dw Y x p| := abs_mul _ _
    _ ≤ (S * (2 * (p : ℝ) ^ (κ - 1))) * (10000 / 9801 * Real.log p * (2 * (p : ℝ) ^ (-θ))) :=
        mul_le_mul hg1 hD (abs_nonneg _) (by positivity)
    _ = S * (40000 / 9801) * (Real.log p * (p : ℝ) ^ (κ - 1)) * (p : ℝ) ^ (-θ) := by ring
    _ ≤ S * (40000 / 9801) * 500 * (p : ℝ) ^ (-θ) := by gcongr
    _ ≤ 2500 * S * (p : ℝ) ^ (-θ) := by
        have : S * (40000 / 9801) * 500 ≤ 2500 * S := by nlinarith
        exact mul_le_mul_of_nonneg_right this hpθ

/-- (8.14), pointwise: `|g(x) D_x({p})| ≤ 2500 S Φ_p(x)`. -/
theorem Dw_pt (hG : Good Y CK) {g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hg : ∀ x, 0 < x → |g x| ≤ S * x ^ (κ - 1)) (p : ℕ) {x : ℝ} (hx : 0 < x) :
    |g x * Dw Y x p| ≤ 2500 * S * Phi p x := by
  by_cases h : Dw Y x p = 0
  · rw [h, mul_zero, abs_zero]; exact mul_nonneg (by positivity) (Phi_nonneg p x)
  have hn1 := ind_nonneg ((p : ℝ) - 101 * (p : ℝ) ^ θ₁) p _ (rpow_nonneg (Nat.cast_nonneg p) (-θ₁)) x
  have hn2 := ind_nonneg ((p : ℝ) - 101 * (p : ℝ) ^ θ₂) p _ (rpow_nonneg (Nat.cast_nonneg p) (-θ₂)) x
  have h25 : 0 ≤ 2500 * S := by positivity
  rcases hl_cases x with hθ | hθ
  · obtain ⟨hmem, hb⟩ := Dw_pt_aux hG hS hg hx h hθ (by norm_num [θ₁]) (by norm_num [θ₁])
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ h25)
    unfold Phi; rw [indicator_of_mem hmem]; linarith
  · obtain ⟨hmem, hb⟩ := Dw_pt_aux hG hS hg hx h hθ (by norm_num [θ₂]) (by norm_num [θ₂])
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ h25)
    unfold Phi; rw [indicator_of_mem hmem]; linarith

/-- (8.14): `x ↦ g(x) D_x({p})` is integrable and `|(Dg)(p)| ≤ 505000 S`. -/
theorem Df_int (hG : Good Y CK) {g : ℝ → ℝ} (hgm : Measurable g) {S : ℝ} (hS : 0 ≤ S)
    (hg : ∀ x, 0 < x → |g x| ≤ S * x ^ (κ - 1)) (p : ℕ) :
    IntegrableOn (fun x => g x * Dw Y x p) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), |g x * Dw Y x p| ≤ 505000 * S := by
  have hPi : Integrable (fun x => 2500 * S * Phi p x) := (Phi_integrable p).const_mul _
  have hle : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖g x * Dw Y x p‖ ≤ 2500 * S * Phi p x :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x (hx : 0 < x) => by
      rw [Real.norm_eq_abs]; exact Dw_pt hG hS hg p hx)
  have hint : IntegrableOn (fun x => g x * Dw Y x p) (Set.Ioi 0) :=
    hPi.integrableOn.mono' (hgm.mul (Dw_measurable Y p)).aestronglyMeasurable hle
  refine ⟨hint, ?_⟩
  calc ∫ x in Set.Ioi (0 : ℝ), |g x * Dw Y x p| ≤ ∫ x in Set.Ioi (0 : ℝ), 2500 * S * Phi p x :=
        integral_mono_ae hint.abs hPi.integrableOn (hle.mono fun x hx => by
          rwa [Real.norm_eq_abs] at hx)
    _ ≤ ∫ x, 2500 * S * Phi p x :=
        setIntegral_le_integral hPi (Eventually.of_forall fun x =>
          mul_nonneg (by positivity) (Phi_nonneg p x))
    _ = 2500 * S * ∫ x, Phi p x := integral_const_mul _ _
    _ ≤ 2500 * S * 202 := mul_le_mul_of_nonneg_left (Phi_integral p) (by positivity)
    _ = 505000 * S := by ring

/-- (4.7): `∑_{n<N} |D_x({n})| n^{-κ} ≤ (101/99) x^{-κ}`. -/
theorem Dw_weight_sum (hG : Good Y CK) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    ∑ n ∈ Finset.range N, |Dw Y x n| * (n : ℝ) ^ (-κ) ≤ 101 / 99 * x ^ (-κ) := by
  rcases lt_or_ge x Y with hxY | hYx
  · simp only [Dw_of_lt hxY, abs_zero, zero_mul, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (rpow_nonneg hx.le _)
  obtain ⟨-, -, -, -, -, -, hsum, -, -⟩ := hG.dw x hYx
  calc ∑ n ∈ Finset.range N, |Dw Y x n| * (n : ℝ) ^ (-κ)
      ≤ ∑ n ∈ Finset.range N, |Dw Y x n| * x ^ (-κ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases h : Dw Y x n = 0
        · simp [h]
        · have hxn := (Dw_supp hG h).2.2.1
          exact mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos hx hxn.le (by norm_num [κ])) (abs_nonneg _)
    _ = (∑ n ∈ Finset.range N, |Dw Y x n|) * x ^ (-κ) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ n ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x n|) * x ^ (-κ) := by
        refine mul_le_mul_of_nonneg_right (sum_le_sum_of_supp (fun i => abs_nonneg _)
          (fun i _ hi => ?_)) (rpow_nonneg hx.le _)
        have h := (Dw_supp hG (abs_ne_zero.mp hi)).2.2.2
        exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h))
    _ ≤ 101 / 99 * x ^ (-κ) := mul_le_mul_of_nonneg_right hsum (rpow_nonneg hx.le _)

/-- (8.14): `∑_p (∫ |g(x) D_x({p})| dx) p^{-κ} ≤ (101/99) ∫ x^{-κ} |g(x)| dx`. -/
theorem Df_wsum (hG : Good Y CK) {g : ℝ → ℝ} {A : ℝ} (h : Dbd g A)
    (hint : ∀ p : ℕ, IntegrableOn (fun x => g x * Dw Y x p) (Set.Ioi 0)) :
    Summable (fun p : ℕ => (∫ x in Set.Ioi (0 : ℝ), |g x * Dw Y x p|) * (p : ℝ) ^ (-κ)) ∧
    ∑' p : ℕ, (∫ x in Set.Ioi (0 : ℝ), |g x * Dw Y x p|) * (p : ℝ) ^ (-κ) ≤ 101 / 99 * A := by
  have hnn : ∀ p : ℕ, 0 ≤ (∫ x in Set.Ioi (0 : ℝ), |g x * Dw Y x p|) * (p : ℝ) ^ (-κ) :=
    fun p => mul_nonneg (integral_nonneg fun x => abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
  have hpart : ∀ N : ℕ, ∑ p ∈ Finset.range N,
      (∫ x in Set.Ioi (0 : ℝ), |g x * Dw Y x p|) * (p : ℝ) ^ (-κ) ≤ 101 / 99 * A := by
    intro N
    have hi : ∀ p ∈ Finset.range N, Integrable (fun x => |g x * Dw Y x p| * (p : ℝ) ^ (-κ))
        (volume.restrict (Set.Ioi (0 : ℝ))) := fun p _ => (hint p).abs.mul_const _
    calc ∑ p ∈ Finset.range N, (∫ x in Set.Ioi (0 : ℝ), |g x * Dw Y x p|) * (p : ℝ) ^ (-κ)
        = ∫ x in Set.Ioi (0 : ℝ), ∑ p ∈ Finset.range N, |g x * Dw Y x p| * (p : ℝ) ^ (-κ) := by
          rw [integral_finset_sum _ hi]
          exact Finset.sum_congr rfl fun p _ => (integral_mul_const _ _).symm
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), 101 / 99 * (x ^ (-κ) * |g x|) := by
          refine integral_mono_ae (integrable_finset_sum _ hi) (h.int.const_mul _)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x (hx : 0 < x) => ?_))
          calc ∑ p ∈ Finset.range N, |g x * Dw Y x p| * (p : ℝ) ^ (-κ)
              = |g x| * ∑ p ∈ Finset.range N, |Dw Y x p| * (p : ℝ) ^ (-κ) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun p _ => by rw [abs_mul]; ring
            _ ≤ |g x| * (101 / 99 * x ^ (-κ)) :=
                mul_le_mul_of_nonneg_left (Dw_weight_sum hG hx N) (abs_nonneg _)
            _ = 101 / 99 * (x ^ (-κ) * |g x|) := by ring
      _ = 101 / 99 * ∫ x in Set.Ioi (0 : ℝ), x ^ (-κ) * |g x| := integral_const_mul _ _
      _ ≤ 101 / 99 * A := mul_le_mul_of_nonneg_left h.intle (by norm_num)
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

end SF.Lin
