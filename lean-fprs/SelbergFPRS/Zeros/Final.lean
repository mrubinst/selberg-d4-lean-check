import SelbergFPRS.Zeros.Coeffs

/-!
# The sign change and the real zero ((10.12)–(10.18) at real `σ`)

We evaluate `F` at `σ₋ = 53/100` and `σ₊ = 57/100`, both in `(21/40, 23/40)`. There
`P^{β-σ₊} = Y^{-2/125} → 0` and `P^{β-σ₋} = Y^{2/125} → ∞`, so `S(σ₊) ≥ 1/3 - o(1)` while
`S(σ₋) → -∞`; the remainders of Proposition 10.2 and the reflected term (10.12) are `o(1)`.
The intermediate value theorem for `σ ↦ F(σ)` (real on the real axis) gives the zero.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace SF.Zeros

/-! ### Asymptotics -/

theorem tY {e : ℝ} (he : e < 0) : Tendsto (fun Y : ℕ => (Y : ℝ) ^ e) atTop (𝓝 0) := by
  have := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, neg_neg] using this

theorem tYtop {e : ℝ} (he : 0 < e) : Tendsto (fun Y : ℕ => (Y : ℝ) ^ e) atTop atTop :=
  (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop

/-- `∑_m m^{-4(1-σ)}`. -/
def Zs (σ : ℝ) : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(4 * (1 - σ)))

/-- The total remainder in `F(σ) = S(σ) + O(⋯)`, written with powers of `Y`. -/
def Err (C₀ C' σ : ℝ) (Y : ℕ) : ℝ :=
  (Gamma (2 * σ))⁻¹ * (KG (2 * σ) * (C₀ * (Y : ℝ) ^ (κ - σ - 49 / 50) +
      C' * (Y : ℝ) ^ (κ - σ - 249 / 250)) +
    π ^ (4 * σ - 2) * (KG (2 - 2 * σ) * (C₀ * (Y : ℝ) ^ (-(4 * σ - 2) + (κ - (1 - σ) - 49 / 50)) +
        C' * (Y : ℝ) ^ (-(4 * σ - 2) + (κ - (1 - σ) - 249 / 250))) +
      Gamma (2 - 2 * σ) * Zs σ * ((Y : ℝ) ^ (-(4 * σ - 2)) +
        (Y : ℝ) ^ (-(4 * σ - 2) + 4 / 5 * (β - (1 - σ))))))

theorem Err_tendsto (C₀ C' : ℝ) {σ : ℝ} (hσ1 : 53 / 100 ≤ σ) (hσ2 : σ ≤ 57 / 100) :
    Tendsto (Err C₀ C' σ) atTop (𝓝 0) := by
  have e1 := tY (e := κ - σ - 49 / 50) (by unfold κ; linarith)
  have e2 := tY (e := κ - σ - 249 / 250) (by unfold κ; linarith)
  have e3 := tY (e := -(4 * σ - 2) + (κ - (1 - σ) - 49 / 50)) (by unfold κ; linarith)
  have e4 := tY (e := -(4 * σ - 2) + (κ - (1 - σ) - 249 / 250)) (by unfold κ; linarith)
  have e5 := tY (e := -(4 * σ - 2)) (by linarith)
  have e6 := tY (e := -(4 * σ - 2) + 4 / 5 * (β - (1 - σ))) (by unfold β; linarith)
  have := ((((e1.const_mul C₀).add (e2.const_mul C')).const_mul (KG (2 * σ))).add
    (((((e3.const_mul C₀).add (e4.const_mul C')).const_mul (KG (2 - 2 * σ))).add
      ((e5.add e6).const_mul (Gamma (2 - 2 * σ) * Zs σ))).const_mul (π ^ (4 * σ - 2)))).const_mul
    (Gamma (2 * σ))⁻¹
  simp only [mul_zero, add_zero] at this
  exact this

/-! ### Powers of `P` -/

theorem P_pow {Y : ℕ} (hY : 0 < Y) (s : ℝ) : Pr Y ^ β * Pr Y ^ (-s) = (Y : ℝ) ^ (4 / 5 * (β - s)) := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hP : 0 < Pr Y := by unfold Pr; positivity
  rw [← rpow_add hP, Pr, ← rpow_mul hY0.le]; ring_nf

theorem Pr_gt_one {Y : ℕ} (hY : 2 ≤ Y) : 1 < Pr Y := by
  unfold Pr; exact one_lt_rpow (by exact_mod_cast (by omega : 1 < Y)) (by norm_num)

theorem Pr_sq {Y : ℕ} (hY : 2 ≤ Y) : (Y : ℝ) < Pr Y ^ 2 := by
  have hY1 : (1 : ℝ) < Y := by exact_mod_cast (by omega : 1 < Y)
  rw [Pr, ← rpow_natCast, ← rpow_mul (by linarith)]
  calc (Y : ℝ) = (Y : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
    _ < (Y : ℝ) ^ ((4 : ℝ) / 5 * ((2 : ℕ) : ℝ)) :=
        rpow_lt_rpow_of_exponent_lt hY1 (by norm_num)

/-! ### The analytic estimate `|F(σ) - S(σ)| ≤ Err` -/

theorem F_close {Y : ℕ} (hY : GoodY Y) {c : ℕ → ℝ} (h : CoefHyp Y c) {f : ℝ → ℝ}
    (hf : DensOK f) {a : ℕ → ℝ} (hΘc : ContinuousOn (thetaSum Y a) (Ioi 0))
    (hΘ : ∀ t : ℝ, 0 < t → thetaSum Y a t =
      Hfun Y (zIn Y c) f t + t ^ (-(2 : ℝ)) * Hfun Y (zIn Y c) f (1 / t))
    (hz : WSummable (zIn Y c)) {C₀ C' : ℝ} (hW : wnorm (zIn Y c) ≤ C₀)
    (hD : ∫ x in Ioi 0, x ^ (-κ) * |f x| ≤ C' * (Y : ℝ) ^ (-(249 / 250 : ℝ)))
    {σ : ℝ} (hσ1 : 53 / 100 ≤ σ) (hσ2 : σ ≤ 57 / 100) :
    |Lam Y a σ * qY Y ^ (2 * σ) * (Gamma (2 * σ))⁻¹ - Ssum Y (zIn Y c) σ| ≤ Err C₀ C' σ Y := by
  have hz0 : zIn Y c 0 = 0 := by simp [zIn, eulerCoeff_zero, h.c_small (Nat.zero_le Y)]
  have hA1 : AlphaOK (2 * σ) := ⟨by linarith, by linarith⟩
  have hA2 : AlphaOK (2 - 2 * σ) := ⟨by linarith, by linarith⟩
  have hL := Lam_approx hY hz hz0 hf hΘc hΘ hA1 hA2
  have hq := hY.qpos
  have hYp := hY.Ypos
  set q := qY Y with hqdef
  set G1 := Gamma (2 * σ)
  set G2 := Gamma (2 - 2 * σ)
  have hG1 : 0 < G1 := Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < G2 := Gamma_pos_of_pos (by linarith)
  set S1 := Ssum Y (zIn Y c) σ
  set S2 := Ssum Y (zIn Y c) (1 - σ)
  set Lm := Lam Y a σ
  set ε1 := epsR Y (zIn Y c) f (2 * σ)
  set ε2 := epsR Y (zIn Y c) f (2 - 2 * σ)
  have hq1 : q ^ (-(2 * σ)) * q ^ (2 * σ) = 1 := by rw [← rpow_add hq]; simp
  have hq2 : q ^ (-(2 - 2 * σ)) * q ^ (2 * σ) = q ^ (4 * σ - 2) := by
    rw [← rpow_add hq]; ring_nf
  have hG : G1 * G1⁻¹ = 1 := mul_inv_cancel₀ hG1.ne'
  have hid : Lm * q ^ (2 * σ) * G1⁻¹ - S1 =
      (Lm - (G1 * q ^ (-(2 * σ)) * S1 + G2 * q ^ (-(2 - 2 * σ)) * S2)) * (q ^ (2 * σ) * G1⁻¹) +
        G2 * q ^ (4 * σ - 2) * G1⁻¹ * S2 := by
    linear_combination S1 * G1 * G1⁻¹ * hq1 + S1 * hG + G2 * S2 * G1⁻¹ * hq2
  have hk : 0 ≤ q ^ (2 * σ) * G1⁻¹ := by positivity
  have hq4 : q ^ (4 * σ - 2) = π ^ (4 * σ - 2) * (Y : ℝ) ^ (-(4 * σ - 2)) := by
    rw [hqdef, qY, div_rpow pi_pos.le hYp.le, rpow_neg hYp.le, div_eq_mul_inv]
  -- the reflected sum (10.12)
  have hS2 : |S2| ≤ Zs σ * (1 + (Y : ℝ) ^ (4 / 5 * (β - (1 - σ)))) := by
    have := h.S_abs (s := 1 - σ) (Z := Zs σ) (by linarith)
      (fun q => abs_Zq_le_tsum (by linarith))
    rwa [P_pow (by have := hY.pos; omega)] at this
  -- the remainders (10.9), (10.10)
  have hWD : ∀ s : ℝ, 0 < s → s ≤ κ → epsR Y (zIn Y c) f (2 * s) ≤
      KG (2 * s) * (C₀ * (Y : ℝ) ^ (κ - s - 49 / 50) + C' * (Y : ℝ) ^ (κ - s - 249 / 250)) := by
    intro s hs0 hsκ
    unfold epsR
    rw [show 2 * s / 2 = s by ring]
    have hKG : 0 ≤ KG (2 * s) := KG_nonneg (by positivity)
    have e1 : 0 ≤ (Y : ℝ) ^ (κ - s - 49 / 50) := rpow_nonneg hYp.le _
    have e2 : 0 ≤ (Y : ℝ) ^ (κ - s) := rpow_nonneg hYp.le _
    have hsplit : (Y : ℝ) ^ (κ - s - 249 / 250) =
        (Y : ℝ) ^ (κ - s) * (Y : ℝ) ^ (-(249 / 250 : ℝ)) := by
      rw [← rpow_add hYp]; ring_nf
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hKG
    · rw [mul_comm C₀]; exact mul_le_mul_of_nonneg_left hW e1
    · rw [hsplit]
      calc (Y : ℝ) ^ (κ - s) * ∫ x in Ioi 0, x ^ (-κ) * |f x| ≤
            (Y : ℝ) ^ (κ - s) * (C' * (Y : ℝ) ^ (-(249 / 250 : ℝ))) :=
            mul_le_mul_of_nonneg_left hD e2
        _ = C' * ((Y : ℝ) ^ (κ - s) * (Y : ℝ) ^ (-(249 / 250 : ℝ))) := by ring
  have hε1 : ε1 ≤ KG (2 * σ) * (C₀ * (Y : ℝ) ^ (κ - σ - 49 / 50) +
      C' * (Y : ℝ) ^ (κ - σ - 249 / 250)) := hWD σ (by linarith) (by unfold κ; linarith)
  have hε2 : ε2 ≤ KG (2 - 2 * σ) * (C₀ * (Y : ℝ) ^ (κ - (1 - σ) - 49 / 50) +
      C' * (Y : ℝ) ^ (κ - (1 - σ) - 249 / 250)) := by
    have := hWD (1 - σ) (by linarith) (by unfold κ; linarith)
    rwa [show 2 * (1 - σ) = 2 - 2 * σ by ring] at this
  have hε1' : 0 ≤ ε1 := epsR_nonneg hA1.pos
  have hε2' : 0 ≤ ε2 := epsR_nonneg hA2.pos
  rw [hid]
  have hpiY : 0 ≤ π ^ (4 * σ - 2) * (Y : ℝ) ^ (-(4 * σ - 2)) := by positivity
  calc |(Lm - (G1 * q ^ (-(2 * σ)) * S1 + G2 * q ^ (-(2 - 2 * σ)) * S2)) * (q ^ (2 * σ) * G1⁻¹) +
        G2 * q ^ (4 * σ - 2) * G1⁻¹ * S2|
      ≤ |Lm - (G1 * q ^ (-(2 * σ)) * S1 + G2 * q ^ (-(2 - 2 * σ)) * S2)| * (q ^ (2 * σ) * G1⁻¹) +
          G2 * q ^ (4 * σ - 2) * G1⁻¹ * |S2| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        have h0 : 0 ≤ G2 * q ^ (4 * σ - 2) * G1⁻¹ := by positivity
        rw [abs_mul _ (q ^ (2 * σ) * G1⁻¹), abs_of_nonneg hk, abs_mul (G2 * q ^ (4 * σ - 2) * G1⁻¹) S2,
          abs_of_nonneg h0]
    _ ≤ (q ^ (-(2 * σ)) * ε1 + q ^ (-(2 - 2 * σ)) * ε2) * (q ^ (2 * σ) * G1⁻¹) +
          G2 * q ^ (4 * σ - 2) * G1⁻¹ * (Zs σ * (1 + (Y : ℝ) ^ (4 / 5 * (β - (1 - σ))))) := by
        gcongr
    _ = G1⁻¹ * (ε1 + q ^ (4 * σ - 2) * (ε2 + G2 * (Zs σ * (1 + (Y : ℝ) ^ (4 / 5 * (β - (1 - σ))))))) := by
        have e1 : q ^ (-(2 * σ)) * ε1 * (q ^ (2 * σ) * G1⁻¹) = G1⁻¹ * ε1 := by
          linear_combination (ε1 * G1⁻¹) * hq1
        have e2 : q ^ (-(2 - 2 * σ)) * ε2 * (q ^ (2 * σ) * G1⁻¹) = G1⁻¹ * (q ^ (4 * σ - 2) * ε2) := by
          linear_combination (ε2 * G1⁻¹) * hq2
        rw [add_mul, e1, e2]; ring
    _ ≤ G1⁻¹ * (KG (2 * σ) * (C₀ * (Y : ℝ) ^ (κ - σ - 49 / 50) +
          C' * (Y : ℝ) ^ (κ - σ - 249 / 250)) +
          (π ^ (4 * σ - 2) * (Y : ℝ) ^ (-(4 * σ - 2))) * (KG (2 - 2 * σ) *
            (C₀ * (Y : ℝ) ^ (κ - (1 - σ) - 49 / 50) + C' * (Y : ℝ) ^ (κ - (1 - σ) - 249 / 250)) +
            G2 * (Zs σ * (1 + (Y : ℝ) ^ (4 / 5 * (β - (1 - σ))))))) := by
        rw [hq4]
        gcongr
    _ = Err C₀ C' σ Y := by
        unfold Err
        rw [rpow_add hYp (-(4 * σ - 2)) (κ - (1 - σ) - 49 / 50),
          rpow_add hYp (-(4 * σ - 2)) (κ - (1 - σ) - 249 / 250),
          rpow_add hYp (-(4 * σ - 2)) (4 / 5 * (β - (1 - σ)))]
        ring

end SF.Zeros
