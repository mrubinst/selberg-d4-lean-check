import SelbergFPRS.Params
import SelbergFPRS.Inputs
import SelbergFPRS.Bessel
import SelbergFPRS.Dop
import SelbergFPRS.Kernel
import SelbergFPRS.Linear.ThetaRel

/-!
# The linear problem and the theta relation (§6, Lemma 6.1)

Module **Linear**. Uses the interfaces of Bessel (`gauss_pair`), Dop (`Dw_props`,
`Dw_measurable`) and Kernel (`kernel_bound`, `Lx_measurable`). Builds `K` on
inputs and densities, `f = Kz - K²z + ⋯` (pointwise series; no completeness needed), `T z = -D(z - f)`,
and proves the fields of `IsCorrection` (defined in `Params`).

Files: `Linear/Basic.lean` (generic facts, the kernel, `K`), `Linear/Series.lean` (the series
(6.1), `f = K(z - f)`, linearity), `Linear/Dpart.lean` (the bounds (8.14) on `Df`),
`Linear/Theta.lean` (the Gaussian identity (5.3)), `Linear/ThetaRel.lean` (Lemma 6.1).
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF

namespace Lin

variable {Y : ℕ} {CK : ℝ}

theorem innorm_nonneg (z : ℕ → ℝ) : 0 ≤ innorm z :=
  add_nonneg (tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
    (Real.iSup_nonneg fun n => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))

theorem fz_Dint (hG : Good Y CK) {z : ℕ → ℝ} (hz : InBounded z) (p : ℕ) :
    IntegrableOn (fun x => fz Y z x * Dw Y x p) (Set.Ioi 0) :=
  (Df_int hG (fz_dbd hG hz).meas (fz_dbd hG hz).nonneg (fun x hx => (fz_dbd hG hz).pt hx) p).1

/-- §6 for one large `Y`: `T z = -Dz + Df` has the properties `IsCorrection`. -/
theorem isCorrection (hG : Good Y CK) : IsCorrection Y (1010000 * CK) (Tc Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- supp
    intro z n h
    by_contra hn
    apply h
    have hD : ∀ x : ℝ, Dw Y x n = 0 := fun x => by
      by_contra hx
      obtain ⟨hYx, hp, hxn, -⟩ := Dw_supp hG hx
      exact hn ⟨hp, by exact_mod_cast hYx.trans_lt hxn⟩
    simp [Tc, Dseq, hD]
  · -- sub
    intro z z' hz hz' n
    have he : (fun x => fz Y (fun m => z m - z' m) x * Dw Y x n) =
        fun x => fz Y z x * Dw Y x n - fz Y z' x * Dw Y x n := by
      funext x; rw [fz_sub hG hz hz' x]; ring
    simp only [Tc]
    rw [he, integral_sub (fz_Dint hG hz n) (fz_Dint hG hz' n)]
    simp only [Dseq, sub_mul, Finset.sum_sub_distrib]
    ring
  · -- rem, (8.14)
    intro z hz
    have hTD : ∀ n, Tc Y z n + Dseq Y z n = ∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n :=
      fun n => by simp only [Tc]; ring
    simp_rw [hTD]
    have h := fz_dbd hG hz
    have hA : Ain Y z ≤ CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z := (hG.kb2 z hz).2
    have hA0 := Ain_nonneg z hG
    have hws := Df_wsum hG h (fz_Dint hG hz)
    have hle : ∀ n : ℕ, |∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n| * (n : ℝ) ^ (-κ) ≤
        (∫ x in Set.Ioi (0 : ℝ), |fz Y z x * Dw Y x n|) * (n : ℝ) ^ (-κ) := fun n =>
      mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (rpow_nonneg (Nat.cast_nonneg _) _)
    have hsum : WSummable fun n => ∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)) hle hws.1
    refine ⟨hsum, ?_, fun n => ?_⟩
    · calc wnorm (fun n => ∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n)
          ≤ ∑' n : ℕ, (∫ x in Set.Ioi (0 : ℝ), |fz Y z x * Dw Y x n|) * (n : ℝ) ^ (-κ) :=
            Summable.tsum_le_tsum hle hsum hws.1
        _ ≤ 101 / 99 * (2 * Ain Y z) := hws.2
        _ ≤ 1010000 * Ain Y z := by linarith
        _ ≤ 1010000 * (CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z) := by linarith
        _ = 1010000 * CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z := by ring
    · calc |∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n|
          ≤ ∫ x in Set.Ioi (0 : ℝ), |fz Y z x * Dw Y x n| := abs_integral_le_integral_abs
        _ ≤ 505000 * (2 * Ain Y z) :=
            (Df_int hG h.meas h.nonneg (fun x hx => h.pt hx) n).2
        _ ≤ 1010000 * (CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z) := by linarith
        _ = 1010000 * CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z := by ring
  · -- dens
    intro z hz hz0
    have h := fz_dbd hG hz
    have hA : Ain Y z ≤ CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z := (hG.kb2 z hz).2
    have hA0 := Ain_nonneg z hG
    refine ⟨fz Y z, h.densOK, ?_, fun n => rfl, fun t ht => theta_split hG hz hz0 ht⟩
    calc dnorm (fz Y z) ≤ 2 * (2 * Ain Y z) := h.dnorm_le
      _ ≤ 1010000 * (CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z) := by linarith
      _ = 1010000 * CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z := by ring
  · -- theta (Lemma 6.1)
    intro z hz hz0 t ht
    have h1 := theta_split hG hz hz0 ht
    have h2 := theta_split hG hz hz0 (one_div_pos.mpr ht)
    rw [one_div_one_div] at h2
    rw [h1, h2]
    have e : t ^ (-(2 : ℝ)) * (1 / t) ^ (-(2 : ℝ)) = 1 := by
      rw [one_div, inv_rpow ht.le]
      exact mul_inv_cancel₀ (rpow_pos_of_pos ht _).ne'
    linear_combination (-(Hfun Y z (fz Y z) t)) * e

end Lin

/-- §6: for large `Y` the operator `T` exists, with an absolute constant `C`. -/
theorem correction_exists (hS : SelbergMeanSquare) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∃ T : (ℕ → ℝ) → (ℕ → ℝ), IsCorrection Y C T := by
  obtain ⟨CK, hCK, hkb⟩ := kernel_bound hS
  refine ⟨1010000 * CK, by positivity, ?_⟩
  have hsmall : ∀ᶠ Y : ℕ in atTop, CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) ≤ 1 / 4 := by
    have h : Tendsto (fun Y : ℕ => CK * (Y : ℝ) ^ (-(249 / 250 : ℝ))) atTop (nhds 0) := by
      have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 249 / 250)).comp
        tendsto_natCast_atTop_atTop).const_mul CK
      simpa using this
    exact h.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hkb, Dw_props, hsmall, eventually_ge_atTop 1] with Y h1 h2 h3 h4
  exact ⟨Lin.Tc Y, Lin.isCorrection ⟨h4, hCK, h1.1, h1.2.1, h1.2.2, h3, h2⟩⟩

end SF
