import SelbergFPRS.Linear.Theta

/-!
# Linear module, part 5: Lemma 6.1, `Θ(t) = H(t) + t^{-2} H(1/t)`

Three interchanges: `∑_n (Dz)_p G_t(p) = ∑_n z_n D_n G_t` (step A), `∑_p (Df)_p G_t(p) =
∫ f(x) D_x G_t dx` (step B), and `∫ f G_t = t^{-2} H(1/t)` by `f = K(z - f)`, Fubini and (5.3)
(step C).
-/

noncomputable section
open Real Filter MeasureTheory Set

namespace SF.Lin

variable {Y : ℕ} {CK : ℝ} {z : ℕ → ℝ} {t : ℝ}

theorem sum_zDG (hG : Good Y CK) (hz : WSummable z) (hz0 : z 0 = 0) (ht : 0 < t) :
    Summable fun n : ℕ => z n * Dapp Y n (fun p => Gt Y t p) := by
  refine Summable.of_norm_bounded (hz.mul_left (101 / 99 * Bt Y t)) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hz0]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc |z n| * |Dapp Y n (fun p => Gt Y t p)| ≤ |z n| * (101 / 99 * (Bt Y t * (n : ℝ) ^ (-κ))) :=
          mul_le_mul_of_nonneg_left (GD_bound hG ht hn') (abs_nonneg _)
      _ = 101 / 99 * Bt Y t * (|z n| * (n : ℝ) ^ (-κ)) := by ring

/-- Step A: `∑_p (Dz)_p G_t(p) = ∑_n z_n D_n G_t`. -/
theorem stepA (hG : Good Y CK) (hz : WSummable z) (ht : 0 < t) :
    Summable (fun n : ℕ => Dseq Y z n * Gt Y t n) ∧
    ∑' n : ℕ, Dseq Y z n * Gt Y t n = ∑' m : ℕ, z m * Dapp Y m (fun p => Gt Y t p) := by
  set f : ℕ → ℕ → ℝ := fun m n => z m * Dw Y m n * Gt Y t n with hf
  have hrow : ∀ m : ℕ, ∀ n ∉ Rg (m : ℝ), f m n = 0 := fun m n hn => by
    simp only [hf, Dw_row_zero hG _ hn, mul_zero, zero_mul]
  have hrowsum : ∀ m : ℕ, ∑' n, |f m n| ≤ 101 / 99 * Bt Y t * (|z m| * (m : ℝ) ^ (-κ)) := by
    intro m
    have he : ∑' n, |f m n| = ∑ n ∈ Rg (m : ℝ), |f m n| :=
      (hasSum_sum_of_ne_finset_zero fun n hn => by rw [hrow m n hn, abs_zero]).tsum_eq
    rw [he]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : ∀ n, f 0 n = 0 := fun n => by
        simp only [hf, Dw_of_lt (show ((0 : ℕ) : ℝ) < Y by simpa using hG.Ypos), mul_zero,
          zero_mul]
      simp only [h0, abs_zero, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (Bt_pos Y t).le)
        (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
    · have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      calc ∑ n ∈ Rg (m : ℝ), |f m n| = |z m| * ∑ n ∈ Rg (m : ℝ), |Dw Y m n| * |Gt Y t n| := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ => by simp only [hf, abs_mul]; ring
        _ ≤ |z m| * (101 / 99 * (Bt Y t * (m : ℝ) ^ (-κ))) :=
            mul_le_mul_of_nonneg_left (Dsum_abs_le hG hm'
              (mul_nonneg (Bt_pos Y t).le (rpow_nonneg hm'.le _)) (G_tail hG ht hm')) (abs_nonneg _)
        _ = 101 / 99 * Bt Y t * (|z m| * (m : ℝ) ^ (-κ)) := by ring
  have habs : Summable (fun q : ℕ × ℕ => |f q.1 q.2|) := by
    rw [summable_prod_of_nonneg (fun q => abs_nonneg _)]
    refine ⟨fun m => summable_of_ne_finset_zero (s := Rg (m : ℝ)) fun n hn => ?_, ?_⟩
    · simp only [hrow m n hn, abs_zero]
    · exact Summable.of_nonneg_of_le (fun m => tsum_nonneg fun n => abs_nonneg _) hrowsum
        (hz.mul_left _)
  have hsf : Summable (Function.uncurry f) := habs.of_abs
  have hcol : ∀ n : ℕ, Dseq Y z n * Gt Y t n = ∑' m, f m n := fun n => by
    rw [Dseq_eq_tsum hG, ← tsum_mul_right]
  have hrowe : ∀ m : ℕ, ∑' n, f m n = z m * Dapp Y m (fun p => Gt Y t p) := fun m => by
    rw [Dapp_eq_tsum hG, ← tsum_mul_left]
    congr 1; funext n; simp only [hf]; ring
  refine ⟨?_, ?_⟩
  · simp_rw [hcol]
    exact hsf.prod_symm.prod
  · simp_rw [hcol, ← hrowe]
    exact hsf.tsum_comm

/-- Step B: `∑_p (Df)_p G_t(p) = ∫ f(x) D_x G_t dx`. -/
theorem stepB (hG : Good Y CK) (hz : InBounded z) (ht : 0 < t) :
    Summable (fun n : ℕ => (∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n) * Gt Y t n) ∧
    IntegrableOn (fun x => fz Y z x * Dapp Y x (fun p => Gt Y t p)) (Set.Ioi 0) ∧
    ∑' n : ℕ, (∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n) * Gt Y t n =
      ∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dapp Y x (fun p => Gt Y t p) := by
  have h := fz_dbd hG hz
  have hS : 0 ≤ 2 * Ain Y z := h.nonneg
  have hint : ∀ p : ℕ, IntegrableOn (fun x => fz Y z x * Dw Y x p) (Set.Ioi 0) :=
    fun p => (Df_int hG h.meas hS (fun x hx => h.pt hx) p).1
  have hws := Df_wsum hG h hint
  set F : ℕ → ℝ → ℝ := fun n x => fz Y z x * Dw Y x n * Gt Y t n with hF
  have hFi : ∀ n, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n => (hint n).mul_const _
  have hFn : ∀ n : ℕ, ∫ x, ‖F n x‖ ∂(volume.restrict (Set.Ioi (0 : ℝ))) ≤
      Bt Y t * ((∫ x in Set.Ioi (0 : ℝ), |fz Y z x * Dw Y x n|) * (n : ℝ) ^ (-κ)) := by
    intro n
    have e : ∫ x, ‖F n x‖ ∂(volume.restrict (Set.Ioi (0 : ℝ))) = (∫ x in Set.Ioi (0 : ℝ), |fz Y z x * Dw Y x n|) * Gt Y t n := by
      rw [← integral_mul_const]; congr 1; funext x
      simp only [hF, Real.norm_eq_abs]
      rw [abs_mul _ (Gt Y t n), abs_of_pos (Gt_pos _ _ _)]
    rw [e]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Dw_zero_right hG]
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc (∫ x in Set.Ioi (0 : ℝ), |fz Y z x * Dw Y x n|) * Gt Y t n
          ≤ (∫ x in Set.Ioi (0 : ℝ), |fz Y z x * Dw Y x n|) * (Bt Y t * (n : ℝ) ^ (-κ)) :=
            mul_le_mul_of_nonneg_left (Gt_bound hG.Ypos ht hn')
              (integral_nonneg fun x => abs_nonneg _)
        _ = _ := by ring
  have hsum : Summable fun n => ∫ x, ‖F n x‖ ∂(volume.restrict (Set.Ioi (0 : ℝ))) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) hFn
      (hws.1.mul_left _)
  have hpt : ∀ x, Summable fun n => F n x := fun x =>
    summable_of_ne_finset_zero (s := Rg x) fun n hn => by
      simp only [hF, Dw_row_zero hG x hn, mul_zero, zero_mul]
  have htsum : ∀ x, ∑' n, F n x = fz Y z x * Dapp Y x (fun p => Gt Y t p) := fun x => by
    rw [Dapp_eq_tsum hG, ← tsum_mul_left]
    congr 1; funext n; simp only [hF]; ring
  have hB : Integrable (fun x => ∑' n, F n x) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    integrable_tsum_of hFi hsum (Eventually.of_forall hpt)
  have hIF : ∀ n : ℕ, ∫ x, F n x ∂(volume.restrict (Set.Ioi (0 : ℝ))) = (∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n) * Gt Y t n :=
    fun n => integral_mul_const _ _
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded hsum (fun n => ?_)
    rw [← hIF]; exact norm_integral_le_integral_norm _
  · exact hB.congr (Eventually.of_forall htsum)
  · simp_rw [← hIF]
    rw [integral_tsum_of_summable_integral_norm hFi hsum]
    simp_rw [htsum]

/-- Step C(i): `∫ (Kz) G_t = ∑ z_n t^{-2} (G_{1/t}(n) - D_n G_{1/t})`. -/
theorem stepC_in (hG : Good Y CK) (hz : InBounded z) (hz0 : z 0 = 0) (ht : 0 < t) :
    ∫ y in Set.Ioi (0 : ℝ), Kin Y z y * Gt Y t y = ∑' n : ℕ, z n *
      (t ^ (-(2 : ℝ)) * (Gt Y (1 / t) n - Dapp Y n (fun p => Gt Y (1 / t) p))) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  set F : ℕ → ℝ → ℝ := fun n y => z n * Lk Y n y * Gt Y t y with hF
  have hb : ∀ n : ℕ, ∀ᵐ y ∂μ, ‖F n y‖ ≤ |z n| * Bt Y t * (y ^ (-κ) * |Lk Y n y|) := fun n =>
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |z n| * |Lk Y n y| * |Gt Y t y| ≤ |z n| * |Lk Y n y| * (Bt Y t * y ^ (-κ)) :=
            mul_le_mul_of_nonneg_left (Gt_abs_bound hG.Ypos ht hy) (by positivity)
        _ = |z n| * Bt Y t * (y ^ (-κ) * |Lk Y n y|) := by ring)
  have hFi : ∀ n, Integrable (F n) μ := fun n =>
    ((Lk_int hG n).const_mul (|z n| * Bt Y t)).mono'
      ((measurable_const.mul (Lk_meas_y Y n)).mul (Gt_meas Y t)).aestronglyMeasurable (hb n)
  have hFn : ∀ n : ℕ, ∫ y, ‖F n y‖ ∂μ ≤ Bt Y t * (|z n| * Lstar Y n) := by
    intro n
    calc ∫ y, ‖F n y‖ ∂μ ≤ ∫ y, |z n| * Bt Y t * (y ^ (-κ) * |Lk Y n y|) ∂μ :=
          integral_mono_ae (hFi n).norm ((Lk_int hG n).const_mul _) (hb n)
      _ = |z n| * Bt Y t * ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lk Y n y| :=
          integral_const_mul _ _
      _ ≤ |z n| * Bt Y t * Lstar Y n :=
          mul_le_mul_of_nonneg_left (Lstar_int' hG n)
            (mul_nonneg (abs_nonneg _) (Bt_pos Y t).le)
      _ = Bt Y t * (|z n| * Lstar Y n) := by ring
  have hsum : Summable fun n => ∫ y, ‖F n y‖ ∂μ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) hFn
      ((hG.kb2 z hz).1.mul_left _)
  have h1 : ∫ y in Set.Ioi (0 : ℝ), Kin Y z y * Gt Y t y = ∫ y, ∑' n, F n y ∂μ := by
    congr 1; funext y; simp only [hF, Kin]; rw [← tsum_mul_right]
  rw [h1, ← integral_tsum_of_summable_integral_norm hFi hsum]
  congr 1; funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hF, hz0]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← (gauss_L hG ht hn').2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [hF, Lk_of_pos hy]; ring

/-- Step C(ii): `∫ (Kf) G_t = ∫ f(x) t^{-2} (G_{1/t}(x) - D_x G_{1/t}) dx` (Fubini). -/
theorem stepC_d (hG : Good Y CK) (ht : 0 < t) {g : ℝ → ℝ} {A : ℝ} (h : Dbd g A) :
    ∫ y in Set.Ioi (0 : ℝ), Kd Y g y * Gt Y t y = ∫ x in Set.Ioi (0 : ℝ), g x *
      (t ^ (-(2 : ℝ)) * (Gt Y (1 / t) x - Dapp Y x (fun p => Gt Y (1 / t) p))) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hP := prod_int hG h.meas (hG.kb3 g h.densOK).1 (Gt_meas Y t) (Bt_pos Y t).le
    (fun y hy => Gt_abs_bound hG.Ypos ht hy)
  calc ∫ y in Set.Ioi (0 : ℝ), Kd Y g y * Gt Y t y
      = ∫ y, ∫ x, g x * Lk Y x y * Gt Y t y ∂μ ∂μ := by
        congr 1; funext y; unfold Kd; rw [← integral_mul_const]
    _ = ∫ x, ∫ y, g x * Lk Y x y * Gt Y t y ∂μ ∂μ :=
        (integral_integral_swap (f := fun x y => g x * Lk Y x y * Gt Y t y) hP).symm
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
        rw [← (gauss_L hG ht hx).2, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
        simp only [Lk_of_pos hy]; ring

/-- Step C: `∫ f G_t = t^{-2} H(1/t)`. -/
theorem stepC (hG : Good Y CK) (hz : InBounded z) (hz0 : z 0 = 0) (ht : 0 < t) :
    ∫ y in Set.Ioi (0 : ℝ), fz Y z y * Gt Y t y = t ^ (-(2 : ℝ)) * Hfun Y z (fz Y z) (1 / t) := by
  have hf := fz_dbd hG hz
  have hKf := Kd_dbd hG hf.meas (hG.kb3 _ hf.densOK).1
  have h1 : ∫ y in Set.Ioi (0 : ℝ), fz Y z y * Gt Y t y =
      ∫ y in Set.Ioi (0 : ℝ), (Kin Y z y * Gt Y t y - Kd Y (fz Y z) y * Gt Y t y) :=
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => by
      rw [fz_eq hG hz hy]; ring
  rw [h1, integral_sub (dbd_G hG ht (Kin_dbd hG hz)) (dbd_G hG ht hKf), stepC_in hG hz hz0 ht,
    stepC_d hG ht hf]
  unfold Hfun
  have e1 : ∀ n : ℕ, z n * (t ^ (-(2 : ℝ)) * (Gt Y (1 / t) n - Dapp Y n (fun p => Gt Y (1 / t) p)))
      = t ^ (-(2 : ℝ)) * (z n * (Gt Y (1 / t) n - Dapp Y n (fun p => Gt Y (1 / t) p))) :=
    fun n => by ring
  have e2 : ∀ x : ℝ, fz Y z x * (t ^ (-(2 : ℝ)) * (Gt Y (1 / t) x - Dapp Y x (fun p => Gt Y (1 / t) p)))
      = t ^ (-(2 : ℝ)) * (fz Y z x * (Gt Y (1 / t) x - Dapp Y x (fun p => Gt Y (1 / t) p))) :=
    fun x => by ring
  simp_rw [e1, e2]
  rw [tsum_mul_left, integral_const_mul, mul_sub]

/-- Lemma 6.1, (6.3): `Θ(t) = H(t) + t^{-2} H(1/t)`. -/
theorem theta_split (hG : Good Y CK) (hz : InBounded z) (hz0 : z 0 = 0) (ht : 0 < t) :
    thetaSum Y (fun n => z n + Tc Y z n) t =
      Hfun Y z (fz Y z) t + t ^ (-(2 : ℝ)) * Hfun Y z (fz Y z) (1 / t) := by
  have hf := fz_dbd hG hz
  have hS1 := sum_zG hG hz.1 hz0 ht
  have hS4 := sum_zDG hG hz.1 hz0 ht
  obtain ⟨hS2, hA⟩ := stepA hG hz.1 ht
  obtain ⟨hS3, hDG, hB⟩ := stepB hG hz ht
  have hC := stepC hG hz hz0 ht
  have e1 : (fun n : ℕ => (z n + Tc Y z n) * Gt Y t n) = fun n => z n * Gt Y t n -
      Dseq Y z n * Gt Y t n + (∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n) * Gt Y t n := by
    funext n; simp only [Tc]; ring
  have hth : thetaSum Y (fun n => z n + Tc Y z n) t = ∑' n : ℕ, z n * Gt Y t n -
      ∑' m : ℕ, z m * Dapp Y m (fun p => Gt Y t p) +
      ∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dapp Y x (fun p => Gt Y t p) := by
    unfold thetaSum
    rw [e1, (hS1.sub hS2).tsum_add hS3, hS1.tsum_sub hS2, hA, hB]
  have hH : Hfun Y z (fz Y z) t = (∑' n : ℕ, z n * Gt Y t n -
      ∑' m : ℕ, z m * Dapp Y m (fun p => Gt Y t p)) -
      ((∫ y in Set.Ioi (0 : ℝ), fz Y z y * Gt Y t y) -
        ∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dapp Y x (fun p => Gt Y t p)) := by
    unfold Hfun
    simp_rw [mul_sub]
    rw [hS1.tsum_sub hS4, integral_sub (dbd_G hG ht hf) hDG]
  rw [hth, hH, ← hC]
  ring

end SF.Lin
