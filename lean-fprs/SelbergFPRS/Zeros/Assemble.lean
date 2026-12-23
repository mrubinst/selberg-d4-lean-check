import SelbergFPRS.Zeros.Final

/-!
# Theorem 1.2 (iii) at real `σ`: the sign change and the intermediate value theorem

With `u = Y^{-2/125}`, `T = (Y^{1/5}/2)^{-1/8} ∑ m^{-3/2} → 0` (the tails (10.13)) and
`Z₁ ≥ 1/3` (the truncated `Z(4σ)` of (13.5)):
`S(57/100) ≥ (1 - u)/3 - u T` and `S(53/100) ≤ (1 - 2^{-0.53} v)/3 + v T` with `v = Y^{2/125}`; with
`|F(σ) - S(σ)| ≤ Err → 0` this gives `F(53/100) < 0 < F(57/100)` for large `Y`.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology

namespace SF.Zeros

variable {Y : ℕ} {c : ℕ → ℝ}

/-- The tails (10.13) on the block: `|Z₁(σ) - Z_q(σ)| ≤ (Y^{1/5}/2)^{-1/8} ∑ m^{-3/2}`. -/
theorem CoefHyp.tails (h : CoefHyp Y c) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∀ q ∈ block Y, |Zq Y 1 σ - Zq Y q σ| ≤
      ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32 := by
  have hY0 : 0 < Y := by have := h.Y2; omega
  have hYp : (0 : ℝ) < Y := by exact_mod_cast hY0
  set L := (Y : ℝ) ^ (1 / 5 : ℝ) / 2 with hLdef
  have hL : 0 < L := by positivity
  have hL2P : L * (2 * Pr Y) = Y := by
    rw [hLdef, Pr, show (Y : ℝ) ^ (1 / 5 : ℝ) / 2 * (2 * (Y : ℝ) ^ ((4 : ℝ) / 5)) =
      (Y : ℝ) ^ (1 / 5 : ℝ) * (Y : ℝ) ^ ((4 : ℝ) / 5) by ring, ← rpow_add hYp]
    norm_num
  intro q hq
  refine Zq_diff (h.blk q hq).1.one_lt.le hσ hL ?_
  calc L * q ≤ L * (2 * Pr Y) := mul_le_mul_of_nonneg_left (h.blk q hq).2.2.1 hL.le
    _ = Y := hL2P

theorem Tt_nonneg (Y : ℕ) : 0 ≤ ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32 :=
  mul_nonneg (rpow_nonneg (by positivity) _) Z32_nonneg

theorem Tt_tendsto :
    Tendsto (fun Y : ℕ => ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32) atTop (𝓝 0) := by
  have hLt : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (1 / 5 : ℝ) / 2) atTop atTop :=
    (tYtop (by norm_num)).atTop_div_const (by norm_num)
  have := ((tendsto_rpow_neg_atTop (y := 1 / 8) (by norm_num)).comp hLt).mul_const Z32
  simpa [Function.comp_def] using this

theorem S_plus (h : CoefHyp Y c) :
    (1 - (Y : ℝ) ^ (-(2 / 125 : ℝ))) / 3 -
      (Y : ℝ) ^ (-(2 / 125 : ℝ)) * (((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32) ≤
      Ssum Y (zIn Y c) (57 / 100) := by
  have hY0 : 0 < Y := by have := h.Y2; omega
  have hu : Pr Y ^ β * Pr Y ^ (-(57 / 100 : ℝ)) = (Y : ℝ) ^ (-(2 / 125 : ℝ)) := by
    rw [P_pow hY0]; unfold β; norm_num
  have hsig := h.sig_ge (σ := 57 / 100) (by norm_num)
  rw [hu] at hsig
  have hu1 : (Y : ℝ) ^ (-(2 / 125 : ℝ)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ Y)) (by norm_num)
  have hZ := third_le_Zq h.Y2 (σ := 57 / 100) (by norm_num)
  have hT0 := Tt_nonneg Y
  have hS := h.S_ge (57 / 100) _ (h.tails (by norm_num))
  set T := ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32
  set u := (Y : ℝ) ^ (-(2 / 125 : ℝ))
  set sg := ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-(57 / 100 : ℝ))
  have h1 : 0 ≤ 1 + sg := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hZ) h1, mul_nonneg (show 0 ≤ sg + u by linarith) hT0]

theorem S_minus (h : CoefHyp Y c)
    (hneg : 1 - (2 : ℝ) ^ (-(53 / 100 : ℝ)) * (Y : ℝ) ^ (2 / 125 : ℝ) ≤ 0) :
    Ssum Y (zIn Y c) (53 / 100) ≤ (1 - (2 : ℝ) ^ (-(53 / 100 : ℝ)) * (Y : ℝ) ^ (2 / 125 : ℝ)) / 3 +
      (Y : ℝ) ^ (2 / 125 : ℝ) * (((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32) := by
  have hY0 : 0 < Y := by have := h.Y2; omega
  have hT0 := Tt_nonneg Y
  have hS := h.S_le (53 / 100) _ (h.tails (by norm_num))
  set T := ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32
  have hu : Pr Y ^ β * Pr Y ^ (-(53 / 100 : ℝ)) = (Y : ℝ) ^ (2 / 125 : ℝ) := by
    rw [P_pow hY0]; unfold β; norm_num
  set u := (Y : ℝ) ^ (2 / 125 : ℝ)
  have hs1 := h.sig_le (σ := 53 / 100) (by norm_num)
  have hs2 := h.sig_ge (σ := 53 / 100) (by norm_num)
  rw [hu] at hs2
  rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h.Ppos.le,
    show Pr Y ^ β * ((2 : ℝ) ^ (-(53 / 100 : ℝ)) * Pr Y ^ (-(53 / 100 : ℝ))) =
      (2 : ℝ) ^ (-(53 / 100 : ℝ)) * (Pr Y ^ β * Pr Y ^ (-(53 / 100 : ℝ))) by ring, hu] at hs1
  have hZ := third_le_Zq h.Y2 (σ := 53 / 100) (by norm_num)
  set sg := ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-(53 / 100 : ℝ))
  have h1 : 1 + sg ≤ 0 := by linarith
  have h2 : -sg * T ≤ u * T := mul_le_mul_of_nonneg_right (by linarith) hT0
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hZ) h1]

theorem ev_plus (C₀ C' : ℝ) :
    ∀ᶠ Y : ℕ in atTop, Err C₀ C' (57 / 100) Y < (1 - (Y : ℝ) ^ (-(2 / 125 : ℝ))) / 3 -
      (Y : ℝ) ^ (-(2 / 125 : ℝ)) * (((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32) := by
  have h1 := Err_tendsto C₀ C' (σ := 57 / 100) (by norm_num) (by norm_num)
  have h2 := tY (e := -(2 / 125 : ℝ)) (by norm_num)
  filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)),
    h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    Tt_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with Y hY1 hY2 hY3
  have hu0 : 0 ≤ (Y : ℝ) ^ (-(2 / 125 : ℝ)) := rpow_nonneg (Nat.cast_nonneg _) _
  have hT0 := Tt_nonneg Y
  set u := (Y : ℝ) ^ (-(2 / 125 : ℝ))
  set T := ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32
  have huT : u * T ≤ u * (1 / 4) := mul_le_mul_of_nonneg_left hY3.le hu0
  nlinarith

theorem ev_minus (C₀ C' : ℝ) :
    ∀ᶠ Y : ℕ in atTop,
      1 - (2 : ℝ) ^ (-(53 / 100 : ℝ)) * (Y : ℝ) ^ (2 / 125 : ℝ) ≤ 0 ∧
      (1 - (2 : ℝ) ^ (-(53 / 100 : ℝ)) * (Y : ℝ) ^ (2 / 125 : ℝ)) / 3 +
        (Y : ℝ) ^ (2 / 125 : ℝ) * (((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32) +
        Err C₀ C' (53 / 100) Y < 0 := by
  set k := (2 : ℝ) ^ (-(53 / 100 : ℝ)) with hk
  have hk0 : 0 < k := by positivity
  have hE := Err_tendsto C₀ C' (σ := 53 / 100) (by norm_num) (by norm_num)
  have hu := tYtop (e := (2 / 125 : ℝ)) (by norm_num)
  filter_upwards [hE.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    Tt_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < k / 12)),
    hu.eventually_ge_atTop (6 / k)] with Y hY1 hY2 hY3
  set u := (Y : ℝ) ^ (2 / 125 : ℝ)
  set T := ((Y : ℝ) ^ (1 / 5 : ℝ) / 2) ^ (-(1 / 8 : ℝ)) * Z32
  have hu0 : 0 ≤ u := rpow_nonneg (Nat.cast_nonneg _) _
  have hku : 6 ≤ k * u := by
    have := mul_le_mul_of_nonneg_left hY3 hk0.le
    rwa [mul_div_cancel₀ _ hk0.ne'] at this
  have huT : u * T ≤ u * (k / 12) := mul_le_mul_of_nonneg_left hY2.le hu0
  constructor <;> nlinarith

/-- Theorem 1.2 (iii), real zero. -/
theorem real_zero_main (C δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    ∀ᶠ Y : ℕ in atTop, ∀ T : (ℕ → ℝ) → (ℕ → ℝ), IsCorrection Y C T →
      ∀ c : ℕ → ℝ, Admissible Y δ c → (∀ q, |cPlant Y q| ≤ δ) → (∀ n, T (zIn Y c) n = c n) →
        ∃ σ : ℝ, 21 / 40 < σ ∧ σ < 23 / 40 ∧ gY Y (eulerCoeff (cTot Y c)) σ = 0 := by
  obtain ⟨C₀, -, hmass⟩ := mass_bound
  filter_upwards [eventually_goodY, block_mem, block_card, hmass, eventually_ge_atTop 2,
    ev_plus C₀ (|C| * C₀), ev_minus C₀ (|C| * C₀)] with Y hY hbm hbc hm hY2 hplus hminus
  intro T hT c hc hpl hTc
  obtain ⟨-, -, hzin, hzC⟩ := hm δ hδ0 hδ c hc hpl
  have hY0 : 0 < Y := by omega
  have hYp : (0 : ℝ) < Y := by exact_mod_cast hY0
  -- the block hypotheses
  have hP1 := Pr_gt_one hY2
  have hcard : 0 < (block Y).card := by
    have h1 : 0 < Pr Y ^ ((3 : ℝ) / 5) / (2 * Real.log (Pr Y)) := by
      have := Real.log_pos hP1
      have : 0 < Pr Y := by linarith
      positivity
    exact_mod_cast h1.trans_le hbc
  have h : CoefHyp Y c := ⟨hY2, hc.1, hbm, hcard, Pr_sq hY2⟩
  have hz0 : zIn Y c 0 = 0 := by simp [zIn, eulerCoeff_zero, h.c_small (Nat.zero_le Y)]
  obtain ⟨f, hf, hfn, -, hΘ⟩ := hT.dens (zIn Y c) hzin hz0
  have hfun : (fun n => zIn Y c n + T (zIn Y c) n) = eulerCoeff (cTot Y c) := by
    funext n; rw [hTc n]; simp [zIn]
  have hΘ' : ∀ t : ℝ, 0 < t → thetaSum Y (eulerCoeff (cTot Y c)) t =
      Hfun Y (zIn Y c) f t + t ^ (-(2 : ℝ)) * Hfun Y (zIn Y c) f (1 / t) := by
    intro t ht; rw [← hfun]; exact hΘ t ht
  have htheta : ∀ t : ℝ, 0 < t → thetaSum Y (eulerCoeff (cTot Y c)) t =
      t ^ (-(2 : ℝ)) * thetaSum Y (eulerCoeff (cTot Y c)) (1 / t) := by
    intro t ht; rw [← hfun]; exact hT.theta _ hzin hz0 t ht
  -- `|c_p| ≤ 1`
  have hct : ∀ n, |cTot Y c n| ≤ 1 := by
    intro n
    by_cases hn : n ∈ block Y
    · rw [h.cTot_small (hbm n hn).2.2.2.le]
      exact (hpl n).trans (hδ.trans (by norm_num))
    · simp only [cTot, cPlant_out hn, zero_add]
      exact (hc.2.2.1 n).trans (hδ.trans (by norm_num))
  obtain ⟨hS, hCont, -⟩ := selberg_of_theta Y hY0 (cTot Y c) hct htheta
  have ha0 : eulerCoeff (cTot Y c) 0 = 0 := eulerCoeff_zero _
  have hΘc := thetaSum_continuousOn hY0 ha0 hS.2.1
  -- the norms
  have hsup : 0 ≤ ⨆ n : ℕ, |zIn Y c n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) :=
    Real.iSup_nonneg fun n => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
  have hwn : 0 ≤ wnorm (zIn Y c) :=
    tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
  have hW : wnorm (zIn Y c) ≤ C₀ := by
    have : wnorm (zIn Y c) ≤ innorm (zIn Y c) := by unfold innorm; linarith
    linarith
  have hinn : 0 ≤ innorm (zIn Y c) := by unfold innorm; linarith
  have hD : ∫ x in Ioi 0, x ^ (-κ) * |f x| ≤ (|C| * C₀) * (Y : ℝ) ^ (-(249 / 250 : ℝ)) := by
    have hs : 0 ≤ sSup ((fun y => y ^ (1 - κ) * |f y|) '' Ioi 0) := by
      refine Real.sSup_nonneg fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := hx
      exact mul_nonneg (rpow_nonneg (le_of_lt hy) _) (abs_nonneg _)
    have h1 : ∫ x in Ioi 0, x ^ (-κ) * |f x| ≤ dnorm f := by unfold dnorm; linarith
    have hu : 0 ≤ (Y : ℝ) ^ (-(249 / 250 : ℝ)) := rpow_nonneg hYp.le _
    calc ∫ x in Ioi 0, x ^ (-κ) * |f x| ≤ C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm (zIn Y c) :=
          h1.trans hfn
      _ ≤ |C| * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm (zIn Y c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hu) hinn
      _ ≤ |C| * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * C₀ :=
          mul_le_mul_of_nonneg_left hzC (mul_nonneg (abs_nonneg _) hu)
      _ = (|C| * C₀) * (Y : ℝ) ^ (-(249 / 250 : ℝ)) := by ring
  -- the values at `σ₋ = 53/100` and `σ₊ = 57/100`
  set F : ℝ → ℝ := fun σ => Lam Y (eulerCoeff (cTot Y c)) σ * qY Y ^ (2 * σ) * (Gamma (2 * σ))⁻¹
    with hF
  have hFp : 0 < F (57 / 100) := by
    have h1 := F_close hY h hf hΘc hΘ' hzin.1 hW hD (σ := 57 / 100) (by norm_num) (by norm_num)
    have h2 := S_plus h
    have := (abs_le.1 h1).1
    simp only [hF]
    linarith
  have hFm : F (53 / 100) < 0 := by
    have h1 := F_close hY h hf hΘc hΘ' hzin.1 hW hD (σ := 53 / 100) (by norm_num) (by norm_num)
    have h2 := S_minus h hminus.1
    have := (abs_le.1 h1).2
    have := hminus.2
    simp only [hF]
    linarith
  -- the intermediate value theorem for `σ ↦ Re F(σ) = F(σ)`
  have hval : ∀ σ : ℝ, gY Y (eulerCoeff (cTot Y c)) σ = ((F σ : ℝ) : ℂ) := fun σ =>
    gY_real hY0 ha0 σ
  set g : ℝ → ℝ := fun σ => (gY Y (eulerCoeff (cTot Y c)) σ).re with hg
  have hgc : Continuous g :=
    Complex.continuous_re.comp (hCont.entire.continuous.comp Complex.continuous_ofReal)
  have hgF : ∀ σ, g σ = F σ := fun σ => by simp only [hg]; rw [hval σ, Complex.ofReal_re]
  obtain ⟨σ, ⟨hσ1, hσ2⟩, hσ⟩ := intermediate_value_Ioo (by norm_num : (53 / 100 : ℝ) ≤ 57 / 100)
    hgc.continuousOn ⟨by rw [hgF]; exact hFm, by rw [hgF]; exact hFp⟩
  refine ⟨σ, by linarith, by linarith, ?_⟩
  rw [hgF] at hσ
  rw [hval σ, hσ, Complex.ofReal_zero]

end SF.Zeros
