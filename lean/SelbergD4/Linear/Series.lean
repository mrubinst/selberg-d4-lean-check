import SelbergD4.Linear.Basic

/-!
# Linear module, part 2: the series `f = Kz - K²z + K³z - ⋯` of (6.1)

The series is taken pointwise; `f = K(z - f)` (§6) is proved by interchanging `K` with the series.
-/

noncomputable section
open Real Filter MeasureTheory Set

namespace SD4.Lin

variable {Y : ℕ} {CK : ℝ}

/-- The iterates `K z, K² z, …`. -/
def Kit (Y : ℕ) (z : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => Kin Y z
  | k + 1 => Kd Y (Kit Y z k)

/-- `f = Kz - K²z + K³z - ⋯`, (6.1). -/
def fz (Y : ℕ) (z : ℕ → ℝ) (y : ℝ) : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * Kit Y z k y

theorem Kit_succ (z : ℕ → ℝ) (k : ℕ) : Kit Y z (k + 1) = Kd Y (Kit Y z k) := rfl

theorem Dbd.kd_int (hG : Good Y CK) {g : ℝ → ℝ} {A : ℝ} (h : Dbd g A) (y : ℝ) :
    IntegrableOn (fun x => g x * Lk Y x y) (Set.Ioi 0) :=
  Kd_int hG h.meas (hG.kb3 g h.densOK).1 y

/-- For large `Y`, `K` halves the norm: `∫ |g| ‖L_x‖_* ≤ A/2`. -/
theorem Ad_le (hG : Good Y CK) {g : ℝ → ℝ} {A : ℝ} (h : Dbd g A) : Ad Y g ≤ A / 2 := by
  have h1 := (hG.kb3 g h.densOK).2
  have h2 := h.dnorm_le
  have hA := h.nonneg
  have he := hG.eps_nonneg
  calc Ad Y g ≤ CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * dnorm g := h1
    _ ≤ CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * (2 * A) := mul_le_mul_of_nonneg_left h2 he
    _ ≤ 1 / 4 * (2 * A) := mul_le_mul_of_nonneg_right hG.small (by linarith)
    _ = A / 2 := by ring

section
variable {z : ℕ → ℝ}

theorem Kit_dbd (hG : Good Y CK) (hz : InBounded z) :
    ∀ k : ℕ, Dbd (Kit Y z k) (Ain Y z * (1 / 2) ^ k)
  | 0 => (Kin_dbd hG hz).mono (by simp)
  | k + 1 => by
      have h := Kit_dbd hG hz k
      rw [Kit_succ]
      exact (Kd_dbd hG h.meas (hG.kb3 _ h.densOK).1).mono
        ((Ad_le hG h).trans (le_of_eq (by rw [pow_succ]; ring)))

theorem Ad_Kit_le (hG : Good Y CK) (hz : InBounded z) (k : ℕ) :
    Ad Y (Kit Y z k) ≤ Ain Y z * (1 / 2) ^ (k + 1) :=
  (Ad_le hG (Kit_dbd hG hz k)).trans (le_of_eq (by rw [pow_succ]; ring))

theorem Kit_nonpos (z : ℕ → ℝ) (k : ℕ) {y : ℝ} (hy : y ≤ 0) : Kit Y z k y = 0 := by
  cases k with
  | zero => exact Kin_nonpos z hy
  | succ k => exact Kd_nonpos _ hy

theorem abs_neg_one_pow_mul (k : ℕ) (a : ℝ) : |(-1 : ℝ) ^ k * a| = |a| := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem Kit_abs_summable (hG : Good Y CK) (hz : InBounded z) {y : ℝ} (hy : 0 < y) :
    Summable fun k => |Kit Y z k y| := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
    (summable_geometric_two.mul_left (Ain Y z * y ^ (κ - 1)))
  calc |Kit Y z k y| ≤ Ain Y z * (1 / 2) ^ k * y ^ (κ - 1) := (Kit_dbd hG hz k).pt hy
    _ = Ain Y z * y ^ (κ - 1) * (1 / 2) ^ k := by ring

theorem tsum_abs_Kit_le (hG : Good Y CK) (hz : InBounded z) {y : ℝ} (hy : 0 < y) :
    ∑' k, |Kit Y z k y| ≤ 2 * Ain Y z * y ^ (κ - 1) := by
  calc ∑' k, |Kit Y z k y| ≤ ∑' k : ℕ, Ain Y z * y ^ (κ - 1) * (1 / 2) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) (Kit_abs_summable hG hz hy)
          (summable_geometric_two.mul_left _)
        calc |Kit Y z k y| ≤ Ain Y z * (1 / 2) ^ k * y ^ (κ - 1) := (Kit_dbd hG hz k).pt hy
          _ = Ain Y z * y ^ (κ - 1) * (1 / 2) ^ k := by ring
    _ = 2 * Ain Y z * y ^ (κ - 1) := by rw [tsum_mul_left, tsum_geometric_two]; ring

theorem fz_summable (hG : Good Y CK) (hz : InBounded z) (y : ℝ) :
    Summable fun k => (-1 : ℝ) ^ k * Kit Y z k y := by
  rcases le_or_gt y 0 with hy | hy
  · simp only [Kit_nonpos z _ hy, mul_zero]; exact summable_zero
  · refine Summable.of_norm_bounded (Kit_abs_summable hG hz hy) (fun k => ?_)
    rw [Real.norm_eq_abs, abs_neg_one_pow_mul]

theorem fz_abs_le (hG : Good Y CK) (hz : InBounded z) {y : ℝ} (hy : 0 < y) :
    |fz Y z y| ≤ 2 * Ain Y z * y ^ (κ - 1) := by
  have hs : Summable fun k => ‖(-1 : ℝ) ^ k * Kit Y z k y‖ := by
    simpa only [Real.norm_eq_abs, abs_neg_one_pow_mul] using Kit_abs_summable hG hz hy
  calc |fz Y z y| = ‖∑' k, (-1 : ℝ) ^ k * Kit Y z k y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖(-1 : ℝ) ^ k * Kit Y z k y‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' k, |Kit Y z k y| := by simp only [Real.norm_eq_abs, abs_neg_one_pow_mul]
    _ ≤ _ := tsum_abs_Kit_le hG hz hy

theorem fz_meas (hG : Good Y CK) (hz : InBounded z) : Measurable (fz Y z) :=
  measurable_tsum_of (fun k => measurable_const.mul (Kit_dbd hG hz k).meas) (fz_summable hG hz)

/-- (6.1): `‖f‖_* ≤ 2 · 2 ∑ |z_n| ‖L_n‖_*`. -/
theorem fz_dbd (hG : Good Y CK) (hz : InBounded z) : Dbd (fz Y z) (2 * Ain Y z) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  set F : ℕ → ℝ → ℝ := fun k y => y ^ (-κ) * |Kit Y z k y|
  have hFi : ∀ k, Integrable (F k) μ := fun k => (Kit_dbd hG hz k).int
  have hFe : ∀ k, ∫ y, ‖F k y‖ ∂μ = ∫ y, F k y ∂μ := fun k =>
    setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => by
      simp only [F, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (rpow_nonneg hy.le _) (abs_nonneg _))]
  have hFn : ∀ k, ∫ y, F k y ∂μ ≤ Ain Y z * (1 / 2) ^ k := fun k => (Kit_dbd hG hz k).intle
  have hF0 : ∀ k, 0 ≤ ∫ y, F k y ∂μ := fun k =>
    setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) =>
      mul_nonneg (rpow_nonneg hy.le _) (abs_nonneg _)
  have hgeo : Summable fun k : ℕ => Ain Y z * (1 / 2) ^ k := summable_geometric_two.mul_left _
  have hsum' : Summable fun k => ∫ y, F k y ∂μ := Summable.of_nonneg_of_le hF0 hFn hgeo
  have hsum : Summable fun k => ∫ y, ‖F k y‖ ∂μ := by simpa only [hFe] using hsum'
  have hpt : ∀ᵐ y ∂μ, Summable fun k => F k y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_)
    exact (Kit_abs_summable hG hz hy).mul_left _
  have hB := integrable_tsum_of hFi hsum hpt
  have hle : ∀ᵐ y ∂μ, ‖y ^ (-κ) * |fz Y z y|‖ ≤ ∑' k, F k y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_)
    have hs : Summable fun k => ‖(-1 : ℝ) ^ k * Kit Y z k y‖ := by
      simpa only [Real.norm_eq_abs, abs_neg_one_pow_mul] using Kit_abs_summable hG hz hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hy.le _) (abs_nonneg _))]
    calc y ^ (-κ) * |fz Y z y| ≤ y ^ (-κ) * ∑' k, |Kit Y z k y| := by
          refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hy.le _)
          calc |fz Y z y| = ‖∑' k, (-1 : ℝ) ^ k * Kit Y z k y‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∑' k, ‖(-1 : ℝ) ^ k * Kit Y z k y‖ := norm_tsum_le_tsum_norm hs
            _ = ∑' k, |Kit Y z k y| := by simp only [Real.norm_eq_abs, abs_neg_one_pow_mul]
      _ = ∑' k, F k y := (tsum_mul_left).symm
  have hmeas : AEStronglyMeasurable (fun y => y ^ (-κ) * |fz Y z y|) μ :=
    ((measurable_id.pow_const _).mul (fz_meas hG hz).abs).aestronglyMeasurable
  have hint : Integrable (fun y => y ^ (-κ) * |fz Y z y|) μ := hB.mono' hmeas hle
  refine ⟨fz_meas hG hz, hint, ?_, fun y hy => rpow_mul_rpow_le hy (fz_abs_le hG hz hy)⟩
  calc ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |fz Y z y| ≤ ∫ y, ∑' k, F k y ∂μ :=
        integral_mono_ae hint hB (hle.mono fun y hy => (le_abs_self _).trans hy)
    _ = ∑' k, ∫ y, F k y ∂μ := (integral_tsum_of_summable_integral_norm hFi hsum).symm
    _ ≤ ∑' k : ℕ, Ain Y z * (1 / 2) ^ k := Summable.tsum_le_tsum hFn hsum' hgeo
    _ = 2 * Ain Y z := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- §6: `f = K(z - f)` on `(0, ∞)`. -/
theorem fz_eq (hG : Good Y CK) (hz : InBounded z) {y : ℝ} (hy : 0 < y) :
    fz Y z y = Kin Y z y - Kd Y (fz Y z) y := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  set F : ℕ → ℝ → ℝ := fun k x => (-1 : ℝ) ^ k * Kit Y z k x * Lk Y x y
  have hFi : ∀ k, Integrable (F k) μ := fun k => by
    refine (((Kit_dbd hG hz k).kd_int hG y).const_mul ((-1 : ℝ) ^ k)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [F]; ring
  have hFn : ∀ k, ∫ x, ‖F k x‖ ∂μ ≤ Ain Y z * y ^ (κ - 1) / 2 * (1 / 2) ^ k := by
    intro k
    have e : ∫ x, ‖F k x‖ ∂μ = ∫ x in Set.Ioi (0 : ℝ), |Kit Y z k x * Lk Y x y| := by
      congr 1; funext x
      simp only [F, Real.norm_eq_abs, mul_assoc, abs_neg_one_pow_mul]
    rw [e]
    have h := Kit_dbd hG hz k
    refine (Kd_abs_le hG h.meas (hG.kb3 _ h.densOK).1 hy).trans ?_
    calc Ad Y (Kit Y z k) * y ^ (κ - 1) ≤ Ain Y z * (1 / 2) ^ (k + 1) * y ^ (κ - 1) :=
          mul_le_mul_of_nonneg_right (Ad_Kit_le hG hz k) (rpow_nonneg hy.le _)
      _ = _ := by rw [pow_succ]; ring
  have hsum : Summable fun k => ∫ x, ‖F k x‖ ∂μ :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun x => norm_nonneg _) hFn
      (summable_geometric_two.mul_left _)
  have hKd : Kd Y (fz Y z) y = ∑' k, (-1 : ℝ) ^ k * Kit Y z (k + 1) y := by
    have h1 : Kd Y (fz Y z) y = ∫ x, ∑' k, F k x ∂μ := by
      unfold Kd; congr 1; funext x
      simp only [F]; rw [fz, ← tsum_mul_right]
    rw [h1, ← integral_tsum_of_summable_integral_norm hFi hsum]
    congr 1; funext k
    rw [Kit_succ]; unfold Kd
    rw [← integral_const_mul]; congr 1; funext x
    simp only [F]; ring
  rw [hKd, fz, (fz_summable hG hz y).tsum_eq_zero_add]
  have : ∀ k : ℕ, (-1 : ℝ) ^ (k + 1) * Kit Y z (k + 1) y = -((-1 : ℝ) ^ k * Kit Y z (k + 1) y) :=
    fun k => by rw [pow_succ]; ring
  simp only [this, tsum_neg, pow_zero, one_mul]
  rfl

end

/-! ### Linearity -/

theorem InBounded.sub {z z' : ℕ → ℝ} (hz : InBounded z) (hz' : InBounded z') :
    InBounded fun n => z n - z' n := by
  obtain ⟨h1, M, hM⟩ := hz
  obtain ⟨h1', M', hM'⟩ := hz'
  refine ⟨?_, M + M', ?_⟩
  · unfold WSummable at *
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)) (fun n => ?_)
      (h1.add h1')
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
  · rintro _ ⟨n, rfl⟩
    have a := hM (Set.mem_range_self n)
    have b := hM' (Set.mem_range_self n)
    simp only at a b ⊢
    calc |z n - z' n| * (n : ℝ) ^ (-(1 / 500 : ℝ))
        ≤ (|z n| + |z' n|) * (n : ℝ) ^ (-(1 / 500 : ℝ)) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ M + M' := by rw [add_mul]; linarith

theorem Kit_sub (hG : Good Y CK) {z z' : ℕ → ℝ} (hz : InBounded z) (hz' : InBounded z') :
    ∀ k : ℕ, Kit Y (fun n => z n - z' n) k = fun y => Kit Y z k y - Kit Y z' k y
  | 0 => by
      funext y
      show Kin Y _ y = Kin Y z y - Kin Y z' y
      unfold Kin
      rw [← (Kin_summable hG hz y).tsum_sub (Kin_summable hG hz' y)]
      congr 1; funext n; ring
  | k + 1 => by
      funext y
      rw [Kit_succ, Kit_succ, Kit_succ, Kit_sub hG hz hz' k]
      unfold Kd
      rw [← integral_sub ((Kit_dbd hG hz k).kd_int hG y) ((Kit_dbd hG hz' k).kd_int hG y)]
      congr 1; funext x; ring

theorem fz_sub (hG : Good Y CK) {z z' : ℕ → ℝ} (hz : InBounded z) (hz' : InBounded z') (y : ℝ) :
    fz Y (fun n => z n - z' n) y = fz Y z y - fz Y z' y := by
  have h : ∀ k, Kit Y (fun n => z n - z' n) k y = Kit Y z k y - Kit Y z' k y :=
    fun k => by rw [Kit_sub hG hz hz' k]
  unfold fz
  simp only [h, mul_sub]
  exact (fz_summable hG hz y).tsum_sub (fz_summable hG hz' y)

end SD4.Lin
