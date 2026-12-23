import SelbergFPRS.Params
import SelbergFPRS.Inputs
import SelbergFPRS.Primes
import SelbergFPRS.Euler
import SelbergFPRS.Change.Final

/-!
# The change caused by new coefficients: Lemma 7.3, (7.16)–(7.17), Lemmas 8.1–8.2

Module **Change**. Uses `BrunTitchmarsh`, `ShiuBound` (hypotheses, `Inputs`), the interfaces of
Primes and Euler, and the definitions in `Params`. The majorant `g` of (7.11) and the
decomposition `n = k⁴ r` of (7.8) are internal to this module.
-/

noncomputable section
open Real Filter

namespace SF

open ChangeAux ChangeAux.LocMaj

/-- Lemma 7.3 with (7.16)–(7.17) and the first part of Lemma 8.2. Here
`ε = ‖c - c'‖_pr` and `w = z(c) - z(c')`. The constant `C₁` is absolute. -/
theorem change_bounds (hBT : BrunTitchmarsh) (hSh : ShiuBound) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∀ η : ℝ, 0 < η → ∀ᶠ Y : ℕ in atTop,
    ∀ c c' : ℕ → ℝ, Admissible Y δ c → Admissible Y δ c' → (∀ q, |cPlant Y q| ≤ δ) →
      InBounded (fun n => zIn Y c n - zIn Y c' n) ∧
      innorm (fun n => zIn Y c n - zIn Y c' n) ≤ C₁ * prnorm (fun n => c n - c' n) ∧
      wnorm (fun n => zIn Y c n - zIn Y c' n) ≤
        (83 / 1000 + C₁ * δ + η) * prnorm (fun n => c n - c' n) ∧
      (∀ n : ℕ, zIn Y c n - zIn Y c' n ≠ 0 → Y < n) ∧
      ∀ p : ℕ, p.Prime → Y < p → ∀ θ : ℝ, (θ = θ₁ ∨ θ = θ₂) →
        ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
          ∑ n ∈ Finset.Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, |zIn Y c n - zIn Y c' n| ≤
            (2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) + C₁ * δ + η) *
              prnorm (fun n => c n - c' n) * (p : ℝ) ^ θ / Real.log p := by
  obtain ⟨CS, X₀, hCS, -, hshiu⟩ := shiu_maj hSh
  have hCW := CW_pos
  refine ⟨3 * CW + 4 * CS + 3, by positivity, ?_⟩
  intro δ hδ hδ4 η hη
  set η₀ := min η 1 with hη₀
  have hη₀0 : 0 < η₀ := lt_min hη one_pos
  have hη₀η : η₀ ≤ η := min_le_left _ _
  have hη₀1 : η₀ ≤ 1 := min_le_right _ _
  obtain ⟨N1, hN1⟩ := cubes_interval hSh (η₀ / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := T1_interval hBT (η₀ / 3) (by positivity)
  filter_upwards [block_mem, ev_hbsum,
    ev_P_ge (max (max ((2 : ℝ) ^ 5000) N1) (16384 * CW / η₀)),
    ev_real_ge (max (max (max N1 N2) (2 * X₀)) 4)] with Y hmem hbsum hPY hYr
  intro c c' hc hc' hpl
  have hs : Setup Y δ c c' := ⟨hδ, hδ4, hc, hc', hpl, hmem, hbsum⟩
  set P := Pr Y with hPdef
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ 5000 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hP5000 : (2 : ℝ) ^ 5000 ≤ P := (le_max_left _ _).trans ((le_max_left _ _).trans hPY)
  have hP16 : (16 : ℝ) ≤ P := h16.trans hP5000
  have hPN1 : N1 ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hPY)
  have hPη : 16384 * CW / P ≤ η₀ := by
    have := (le_max_right _ _).trans hPY
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hP16)]
    rw [div_le_iff₀ hη₀0] at this; linarith
  change InBounded (wD Y c c') ∧ innorm (wD Y c c') ≤ _ * epsD c c' ∧
    wnorm (wD Y c c') ≤ _ * epsD c c' ∧ (∀ n : ℕ, wD Y c c' n ≠ 0 → Y < n) ∧
    ∀ p : ℕ, p.Prime → Y < p → ∀ θ : ℝ, (θ = θ₁ ∨ θ = θ₂) →
      ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
        ∑ n ∈ Finset.Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, |wD Y c c' n| ≤
          _ * epsD c c' * (p : ℝ) ^ θ / Real.log p
  set ε := epsD c c' with hεdef
  have hε0' : 0 ≤ ε := (tsum_nonneg fun n => mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hs.wnorm_d_le
  rcases eq_or_lt_of_le hε0' with hε | hε0
  · -- `ε = 0`: `c = c'`
    have hcc : ∀ n, c n = c' n := fun n => by
      have := hs.abs_d_le n; rw [← hεdef, ← hε] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    have hw : wD Y c c' = fun _ => 0 := by
      have hct : cTot Y c = cTot Y c' := by funext p; simp [cTot, hcc]
      funext n; simp [wD, zIn, hct, hcc]
    rw [hw, ← hε]
    refine ⟨⟨by simp [WSummable], ⟨0, by rintro _ ⟨n, rfl⟩; simp⟩⟩, ?_, ?_, fun n h => absurd rfl h,
      fun p _ _ θ _ X _ _ => ?_⟩
    · simp [innorm, wnorm]
    · simp [wnorm]
    · simp
  -- `ε > 0`
  have hloc := hs.gD_locMaj rfl hε0
  set g := mf (gD Y δ ε c c') with hgdef
  have hg0 : ∀ n, 0 ≤ g n := mf_nonneg hloc.nonneg
  have hw1 : ∀ n, |wD Y c c' n| ≤ ε * g n := hs.w_le_g rfl hε0
  have hw3 : ∀ n, n ≠ 0 → |wD Y c c' n| ≤ T1 Y (fun n => c n - c' n) n + 2 * δ * ε * g n +
      ε * g n * cubeInd P n := fun n hn => hs.w_le_three rfl hε0 hn
  have hwt0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-κ) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- the weighted partial sums (7.17)
  have hpart : ∀ M, ∑ n ∈ Finset.range M, |wD Y c c' n| * (n : ℝ) ^ (-κ) ≤
      (83 / 1000 + 2 * CW * δ + η₀) * ε := by
    intro M
    have hpt : ∀ n ∈ Finset.range M, |wD Y c c' n| * (n : ℝ) ^ (-κ) ≤
        T1 Y (fun n => c n - c' n) n * (n : ℝ) ^ (-κ) + 2 * δ * ε * (g n * (n : ℝ) ^ (-κ)) +
          ε * (g n * cubeInd P n * (n : ℝ) ^ (-κ)) := by
      intro n _
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Real.zero_rpow (show -κ ≠ 0 by unfold κ; norm_num)]
      have := mul_le_mul_of_nonneg_right (hw3 n hn) (hwt0 n)
      linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 := T1_wsum Y (fun n => c n - c' n) M
    have h2 : ∑ q ∈ Finset.range M, |c q - c' q| * xw q ≤ ε :=
      (partial_le_wnorm hs.d_wsum _).trans hs.wnorm_d_le
    have h3 := LocMaj.wsum_le hloc hP16 M
    have h4 := LocMaj.wsum_cube_le hloc hP16 M
    have h5 : 2 * δ * ε * ∑ n ∈ Finset.range M, g n * (n : ℝ) ^ (-κ) ≤ 2 * δ * ε * CW :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h6 : ε * ∑ n ∈ Finset.range M, g n * cubeInd P n * (n : ℝ) ^ (-κ) ≤ ε * η₀ :=
      mul_le_mul_of_nonneg_left (h4.trans hPη) hε0.le
    have h7 : (83 / 1000 : ℝ) * ∑ q ∈ Finset.range M, |c q - c' q| * xw q ≤ 83 / 1000 * ε :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    nlinarith
  have hnn : ∀ n : ℕ, 0 ≤ |wD Y c c' n| * (n : ℝ) ^ (-κ) :=
    fun n => mul_nonneg (abs_nonneg _) (hwt0 n)
  have hws : WSummable (wD Y c c') := summable_of_sum_range_le hnn hpart
  have hwn : wnorm (wD Y c c') ≤ (83 / 1000 + 2 * CW * δ + η₀) * ε :=
    Real.tsum_le_of_sum_range_le hnn hpart
  -- the pointwise sup
  have hsup : ∀ n : ℕ, |wD Y c c' n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) ≤ ε := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (show -(1 / 500 : ℝ) ≠ 0 by norm_num), hε0.le]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hr := hloc.mf_le_rpow hP5000 hn
    have e : (n : ℝ) ^ ((1 : ℝ) / 500) * (n : ℝ) ^ (-(1 / 500 : ℝ)) = 1 := by
      rw [← Real.rpow_add hn0]; norm_num
    have hpos : 0 ≤ (n : ℝ) ^ (-(1 / 500 : ℝ)) := Real.rpow_nonneg hn0.le _
    calc |wD Y c c' n| * (n : ℝ) ^ (-(1 / 500 : ℝ))
        ≤ (ε * (n : ℝ) ^ ((1 : ℝ) / 500)) * (n : ℝ) ^ (-(1 / 500 : ℝ)) :=
          mul_le_mul_of_nonneg_right ((hw1 n).trans
            (mul_le_mul_of_nonneg_left hr hε0.le)) hpos
      _ = ε := by rw [mul_assoc, e, mul_one]
  have hbdd : BddAbove (Set.range fun n : ℕ => |wD Y c c' n| * (n : ℝ) ^ (-(1 / 500 : ℝ))) :=
    ⟨ε, by rintro _ ⟨n, rfl⟩; exact hsup n⟩
  have hC2 : 2 * CW * δ ≤ (3 * CW + 4 * CS + 3) * δ := by nlinarith
  refine ⟨⟨hws, hbdd⟩, ?_, ?_, fun n h => hs.w_supp h, ?_⟩
  · -- `‖w‖_in ≪ ε`
    unfold innorm
    have hs' : (⨆ n : ℕ, |wD Y c c' n| * (n : ℝ) ^ (-(1 / 500 : ℝ))) ≤ ε := ciSup_le hsup
    have : 2 * CW * δ ≤ CW / 2 := by nlinarith
    nlinarith
  · -- (7.17)
    refine hwn.trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    linarith
  · -- the interval estimate (Lemma 8.2)
    intro p _ hYp θ hθ X hX1 hX2
    have hYp' : (Y : ℝ) ≤ p := by exact_mod_cast hYp.le
    have hpN : max (max (max N1 N2) (2 * X₀)) 4 ≤ (p : ℝ) := hYr.trans hYp'
    have hpN1 : N1 ≤ (p : ℝ) := le_trans (by simp) hpN
    have hpN2 : N2 ≤ (p : ℝ) := le_trans (by simp) hpN
    have hpS : max (2 * X₀) 4 ≤ (p : ℝ) := le_trans (max_le (by simp) (by simp)) hpN
    have hp4 : (4 : ℝ) ≤ p := le_trans (by simp) hpN
    set H := (p : ℝ) ^ θ
    set L := Real.log p
    have hL : 0 < L := Real.log_pos (by linarith)
    have hH : 0 ≤ H := Real.rpow_nonneg (by linarith) _
    set I := Finset.Ioc ⌊X - H⌋₊ ⌊X⌋₊
    have hT := hN2 Y (fun n => c n - c' n) ε hs.abs_d_le p hpN2 θ hθ X hX1 hX2
    have hG := shiu_interval hCS hshiu hloc hpS hθ hX1 hX2
    have hK := hN1 P (inQ Y) (gD Y δ ε c c') hPN1 hloc p hpN1 θ hθ X hX1 hX2
    calc ∑ n ∈ I, |wD Y c c' n|
        ≤ ∑ n ∈ I, (T1 Y (fun n => c n - c' n) n + 2 * δ * ε * g n + ε * (g n * cubeInd P n)) :=
          Finset.sum_le_sum fun n hn => by
            have := hw3 n (Ioc_ne_zero hn); linarith
      _ = ∑ n ∈ I, T1 Y (fun n => c n - c' n) n + 2 * δ * ε * ∑ n ∈ I, g n +
            ε * ∑ n ∈ I, g n * cubeInd P n := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) + η₀ / 3) * ε * H / L +
            2 * δ * ε * (2 * CS * H / L) + ε * (η₀ / 3 * H / L) := by
          gcongr
      _ = (2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) + 4 * CS * δ + 2 * η₀ / 3) * (ε * H / L) := by
          ring
      _ ≤ (2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) + (3 * CW + 4 * CS + 3) * δ + η) *
            (ε * H / L) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = _ := by ring

/-- The initial trial `c = 0`: the second part of Lemma 8.2, and the weighted tail used at the
end of the proof of Proposition 8.3. -/
theorem z0_bounds (hBT : BrunTitchmarsh) (hSh : ShiuBound) :
    ∀ η : ℝ, 0 < η → ∀ᶠ Y : ℕ in atTop,
      (∑' n : ℕ, (if (Y : ℝ) ≤ n then |zIn Y 0 n| * (n : ℝ) ^ (-κ) else 0)) ≤ η ∧
      Summable (fun n : ℕ => if (Y : ℝ) ≤ n then |zIn Y 0 n| * (n : ℝ) ^ (-κ) else 0) ∧
      ∀ p : ℕ, p.Prime → Y < p → ∀ θ : ℝ, (θ = θ₁ ∨ θ = θ₂) →
        ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
          ∑ n ∈ Finset.Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, (if (Y : ℝ) ≤ n then |zIn Y 0 n| else 0) ≤
            η * (p : ℝ) ^ θ / Real.log p := by
  intro η hη
  obtain ⟨CS, X₀, hCS, -, hshiu⟩ := shiu_maj hSh
  have hCW := CW_pos
  set μ := min (η / (3 * (CW + 2 * CS + 1))) (1 / 4) with hμdef
  have hD : 0 < 3 * (CW + 2 * CS + 1) := by positivity
  have hμ0 : 0 < μ := lt_min (div_pos hη hD) (by norm_num)
  have hμ1 : μ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hμη : μ * (CW + 2 * CS + 1) ≤ η / 3 := by
    have := min_le_left (η / (3 * (CW + 2 * CS + 1))) (1 / 4)
    rw [← hμdef, le_div_iff₀ hD] at this; linarith
  obtain ⟨N1, hN1⟩ := cubes_interval hSh (η / 3) (by positivity)
  obtain ⟨N3, hN3⟩ := fourth_interval (η / 3) (by positivity)
  filter_upwards [block_mem, ev_hbsum, plant_small μ hμ0,
    ev_P_ge (max (max ((2 : ℝ) ^ 5000) N1) (3 * 16384 * CW / η)),
    ev_real_ge (max (max (max N1 N3) (2 * X₀)) 4), ev_quarter (η / 3) (by positivity),
    eventually_gt_atTop 0] with Y hmem hbsum hpl hPY hYr hq hY0
  have hs0 : Setup0 Y μ := ⟨hμ0.le, hμ1, hpl, hmem, hbsum⟩
  have hloc := hs0.G0_locMaj
  set P := Pr Y with hPdef
  have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ 5000 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hP16 : (16 : ℝ) ≤ P := h16.trans ((le_max_left _ _).trans ((le_max_left _ _).trans hPY))
  have hPN1 : N1 ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hPY)
  have hPη : 16384 * CW / P ≤ η / 3 := by
    have := (le_max_right _ _).trans hPY
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hP16)]
    rw [div_le_iff₀ hη] at this; linarith
  set G := mf (G0 Y) with hGdef
  have hG0 : ∀ n, 0 ≤ G n := mf_nonneg hloc.nonneg
  have hwt0 : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-κ) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hY0' : (0 : ℝ) < Y := by exact_mod_cast hY0
  have hnn : ∀ n : ℕ, 0 ≤ (if (Y : ℝ) ≤ n then |zIn Y 0 n| * (n : ℝ) ^ (-κ) else 0) :=
    fun n => by split_ifs <;> first | exact mul_nonneg (abs_nonneg _) (hwt0 n) | exact le_rfl
  have hpart : ∀ M, ∑ n ∈ Finset.range M,
      (if (Y : ℝ) ≤ n then |zIn Y 0 n| * (n : ℝ) ^ (-κ) else 0) ≤ η := by
    intro M
    have hpt : ∀ n ∈ Finset.range M,
        (if (Y : ℝ) ≤ n then |zIn Y 0 n| * (n : ℝ) ^ (-κ) else 0) ≤
          (if (Y : ℝ) ≤ n then fourthInd n * (n : ℝ) ^ (-κ) else 0) +
            μ * (G n * (n : ℝ) ^ (-κ)) + G n * cubeInd P n * (n : ℝ) ^ (-κ) := by
      intro n _
      have e1 : 0 ≤ μ * (G n * (n : ℝ) ^ (-κ)) := by
        have := hG0 n; have := hwt0 n; positivity
      have e2 : 0 ≤ G n * cubeInd P n * (n : ℝ) ^ (-κ) := by
        have := hG0 n; have := hwt0 n; have := cubeInd_nonneg P n; positivity
      by_cases hYn : (Y : ℝ) ≤ n
      · have hn : n ≠ 0 := by rintro rfl; simp at hYn; linarith
        have h := hs0.z0_le hn
        rw [if_pos hYn] at h ⊢
        rw [if_pos hYn]
        have := mul_le_mul_of_nonneg_right h (hwt0 n)
        linarith
      · rw [if_neg hYn, if_neg hYn]; linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := fourth_wsum Y hY0 M
    have h2 := LocMaj.wsum_le hloc hP16 M
    have h3 := LocMaj.wsum_cube_le hloc hP16 M
    have h4 : μ * ∑ n ∈ Finset.range M, G n * (n : ℝ) ^ (-κ) ≤ μ * CW :=
      mul_le_mul_of_nonneg_left h2 hμ0.le
    have h5 : μ * CW ≤ η / 3 := by nlinarith
    linarith
  refine ⟨Real.tsum_le_of_sum_range_le hnn hpart, summable_of_sum_range_le hnn hpart, ?_⟩
  intro p _ hYp θ hθ X hX1 hX2
  have hYp' : (Y : ℝ) ≤ p := by exact_mod_cast hYp.le
  have hpN : max (max (max N1 N3) (2 * X₀)) 4 ≤ (p : ℝ) := hYr.trans hYp'
  have hpN1 : N1 ≤ (p : ℝ) := le_trans (by simp) hpN
  have hpN3 : N3 ≤ (p : ℝ) := le_trans (by simp) hpN
  have hpS : max (2 * X₀) 4 ≤ (p : ℝ) := le_trans (max_le (by simp) (by simp)) hpN
  have hp4 : (4 : ℝ) ≤ p := le_trans (by simp) hpN
  set H := (p : ℝ) ^ θ
  set L := Real.log p
  have hL : 0 < L := Real.log_pos (by linarith)
  have hH : 0 ≤ H := Real.rpow_nonneg (by linarith) _
  set I := Finset.Ioc ⌊X - H⌋₊ ⌊X⌋₊
  have hF := hN3 p hpN3 θ hθ X hX1 hX2
  have hS := shiu_interval hCS hshiu hloc hpS hθ hX1 hX2
  have hK := hN1 P (inB Y) (G0 Y) hPN1 hloc p hpN1 θ hθ X hX1 hX2
  calc ∑ n ∈ I, (if (Y : ℝ) ≤ n then |zIn Y 0 n| else 0)
      ≤ ∑ n ∈ I, (fourthInd n + μ * G n + G n * cubeInd P n) :=
        Finset.sum_le_sum fun n hn => hs0.z0_le (Ioc_ne_zero hn)
    _ = ∑ n ∈ I, fourthInd n + μ * ∑ n ∈ I, G n + ∑ n ∈ I, G n * cubeInd P n := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ η / 3 * H / L + μ * (2 * CS * H / L) + η / 3 * H / L := by
        gcongr
    _ = (2 * η / 3 + μ * (2 * CS)) * (H / L) := by ring
    _ ≤ η * (H / L) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = η * H / L := by ring

end SF
