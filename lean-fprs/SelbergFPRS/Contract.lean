import SelbergFPRS.Params
import SelbergFPRS.Inputs
import SelbergFPRS.Primes
import SelbergFPRS.Dop
import SelbergFPRS.Euler
import SelbergFPRS.Change
import SelbergFPRS.Contract.PB
import SelbergFPRS.Contract.Pointwise

/-!
# The contraction and the fixed point: (8.1), Proposition 8.3, Proposition 9.1

Module **Contract**. Uses the interfaces of Primes, Dop (`Dw_props`, `Dseq_bound`), Euler
(`mass_bound`), Change (`change_bounds`, `z0_bounds`), and the structure `IsCorrection` (Params)
as a hypothesis on `T`.

* `Contract/Pointwise.lean`: (8.1), `Dseq_pointwise`, from `Dw_props`.
* `Contract/PB.lean`: the finitary bound `PB f M` (`‖f‖_pr ≤ M`), closed under pointwise limits.
* Here: the numerical constant (8.12), Proposition 8.3 ((8.12)–(8.15)) and the successive
  approximation of Proposition 9.1 (uniqueness is not needed).
-/

noncomputable section
open Real Filter Topology

namespace SF

/-- (8.12): `1.001 · (101 / (99 · 0.99)) (2/0.315 + 2/0.505)(π⁴/90 - 1) ≤ 0.88`. -/
lemma const_812 : 1001 / 1000 * (10100 / 9801) *
    (2 * (π ^ 4 / 90 - 1) / (θ₁ - 1 / 200) + 2 * (π ^ 4 / 90 - 1) / (θ₂ - 1 / 200)) ≤
      88 / 100 := by
  have h4 : π ^ 4 < 3.1416 ^ 4 := by
    have := Real.pi_lt_d4
    have := Real.pi_pos
    gcongr
  norm_num [θ₁, θ₂] at h4 ⊢
  linarith

lemma K_nonneg : 0 ≤ π ^ 4 / 90 - 1 := by
  have h4 : (3.14 : ℝ) ^ 4 < π ^ 4 := by
    have := Real.pi_gt_d2
    gcongr
  norm_num at h4 ⊢
  linarith

lemma a_nonneg {θ : ℝ} (hθ : θ = θ₁ ∨ θ = θ₂) : 0 ≤ 2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) := by
  have : 0 < θ - 1 / 200 := by rcases hθ with rfl | rfl <;> norm_num [θ₁, θ₂]
  exact div_nonneg (by linarith [K_nonneg]) this.le

/-- `Tz = -Dz + ρ`: a bound for `Tz` from a pointwise bound `A` on `Dz` at the primes `p > Y`,
a bound `Bw` on `‖Dz‖`, and a bound `R` on `ρ = Tz + Dz`. -/
lemma PB_of_split {Y : ℕ} {Tz D : ℕ → ℝ} {A R Bw M : ℝ}
    (hsupp : ∀ n, Tz n ≠ 0 → n.Prime ∧ Y < n)
    (hA : ∀ p : ℕ, p.Prime → Y < p → |D p| ≤ A)
    (hDs : WSummable D) (hDw : wnorm D ≤ Bw)
    (hRs : WSummable fun n => Tz n + D n) (hR1 : ∀ n, |Tz n + D n| ≤ R)
    (hRw : wnorm (fun n => Tz n + D n) ≤ R) (h1 : A + R ≤ M) (h2 : R + Bw ≤ M) : PB Tz M := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR1 0)
  have hBw0 : 0 ≤ Bw := (wnorm_nonneg D).trans hDw
  have hsplit : ∀ n, |Tz n| ≤ |Tz n + D n| + |D n| := fun n => by
    have := abs_sub (Tz n + D n) (D n)
    simpa using this
  refine ⟨fun n => ?_, fun s => ?_⟩
  · by_cases h : Tz n = 0
    · rw [h, abs_zero]; linarith
    · obtain ⟨hp, hYp⟩ := hsupp n h
      linarith [hsplit n, hR1 n, hA n hp hYp]
  · calc ∑ n ∈ s, |Tz n| * (n : ℝ) ^ (-κ)
        ≤ ∑ n ∈ s, (|Tz n + D n| * (n : ℝ) ^ (-κ) + |D n| * (n : ℝ) ^ (-κ)) := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (hsplit n) (rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ∑ n ∈ s, |Tz n + D n| * (n : ℝ) ^ (-κ) + ∑ n ∈ s, |D n| * (n : ℝ) ^ (-κ) :=
          Finset.sum_add_distrib
      _ ≤ wnorm (fun n => Tz n + D n) + wnorm D :=
          add_le_add (hRs.sum_le_tsum s fun n _ => wterm_nonneg (fun n => Tz n + D n) n)
            (hDs.sum_le_tsum s fun n _ => wterm_nonneg D n)
      _ ≤ M := by linarith

/-- The weighted tail above `Y` is at most the weighted norm. -/
lemma tsum_ind_le {Y : ℕ} {z : ℕ → ℝ} (hz : WSummable z) :
    ∑' n : ℕ, (if (Y : ℝ) ≤ n then |z n| * (n : ℝ) ^ (-κ) else 0) ≤ wnorm z := by
  have hle : ∀ n : ℕ, (if (Y : ℝ) ≤ n then |z n| * (n : ℝ) ^ (-κ) else 0) ≤
      |z n| * (n : ℝ) ^ (-κ) := fun n => by
    split_ifs
    · exact le_rfl
    · exact wterm_nonneg z n
  have h0 : ∀ n : ℕ, 0 ≤ (if (Y : ℝ) ≤ n then |z n| * (n : ℝ) ^ (-κ) else 0) := fun n => by
    split_ifs
    · exact wterm_nonneg z n
    · exact le_rfl
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le h0 hle hz) hz

/-- Propositions 8.3 and 9.1: for a suitable `δ`, and every correcting operator `T` with constant
`C`, there is a trial sequence `c` in the box with `T z(c) = c`. -/
theorem fixed_point (hBT : BrunTitchmarsh) (hSh : ShiuBound) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ ∀ᶠ Y : ℕ in atTop, ∀ T : (ℕ → ℝ) → (ℕ → ℝ),
      IsCorrection Y C T → ∃ c : ℕ → ℝ, Admissible Y δ c ∧ ∀ n, T (zIn Y c) n = c n := by
  obtain ⟨C₁, hC₁, hchange⟩ := change_bounds hBT hSh
  obtain ⟨C₀, hC₀, hmass⟩ := mass_bound
  -- choose `δ` with `C₁ δ ≤ 0.001`
  set δ : ℝ := min (1 / 4) (1 / (1000 * C₁)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hC₁δ : C₁ * δ ≤ 1 / 1000 := by
    have : δ ≤ 1 / (1000 * C₁) := min_le_right _ _
    calc C₁ * δ ≤ C₁ * (1 / (1000 * C₁)) := mul_le_mul_of_nonneg_left this hC₁.le
      _ = 1 / 1000 := by field_simp
  refine ⟨δ, hδ0, hδ4, ?_⟩
  set Cp : ℝ := max C 0 with hCp
  have hsmall : ∀ᶠ Y : ℕ in atTop,
      Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * (C₀ + C₁) ≤ δ / 1000 := by
    have h0 : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (-(249 / 250 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    have h : Tendsto (fun Y : ℕ => Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * (C₀ + C₁)) atTop
        (𝓝 (Cp * 0 * (C₀ + C₁))) := (h0.const_mul Cp).mul_const _
    rw [mul_zero, zero_mul] at h
    exact h.eventually (eventually_le_nhds (by positivity))
  filter_upwards [hchange δ hδ0 hδ4 (1 / 1000) (by norm_num),
    z0_bounds hBT hSh (δ / 100) (by positivity), hmass, plant_small δ hδ0, Dseq_pointwise,
    Dseq_bound, hsmall] with Y hch hz0 hmY hpl hDp hDb hsm
  intro T hT
  have hpl' : ∀ q, |cPlant Y q| ≤ δ := hpl
  have hYa : 0 ≤ (Y : ℝ) ^ (-(249 / 250 : ℝ)) := rpow_nonneg (Nat.cast_nonneg _) _
  have hρ0 : 0 ≤ Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) := mul_nonneg (le_max_right _ _) hYa
  have hR0' : Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * C₀ ≤ δ / 1000 := by
    have := mul_nonneg hρ0 hC₁.le
    nlinarith
  have hR1' : Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * C₁ ≤ 1 / 4000 := by
    have := mul_nonneg hρ0 hC₀.le
    nlinarith
  have hremC : ∀ (z : ℕ → ℝ) (B : ℝ), innorm z ≤ B →
      C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z ≤ Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * B :=
    fun z B h =>
      calc C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z
          ≤ Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hYa)
              (innorm_nonneg z)
        _ ≤ Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * B := mul_le_mul_of_nonneg_left h hρ0
  have hadm0 : Admissible Y δ 0 :=
    admissible_iff.2 ⟨fun n h => (h (by simp)).elim, PB.zero.mono hδ0.le⟩
  ------------------------------------------------------------------
  -- Proposition 8.3, first iterate: `‖T z(0)‖_pr ≤ δ / 10`
  have hfirst : PB (T (zIn Y 0)) (δ / 10) := by
    obtain ⟨-, -, hz0in, hz0n⟩ := hmY δ hδ0 hδ4 0 hadm0 hpl'
    obtain ⟨hRs, hRw, hR1⟩ := hT.rem _ hz0in
    obtain ⟨hDs, hDw⟩ := hDb _ hz0in.1
    obtain ⟨hz0t, -, hz0I⟩ := hz0
    have hRb := hremC _ _ hz0n
    refine PB_of_split (hT.supp _) (A := 1001 / 1000 * (10100 / 9801) * (δ / 100 + δ / 100))
      (fun p hp hYp => hDp _ p hp hYp _ _ (by positivity) (by positivity)
        (hz0I p hp hYp θ₁ (Or.inl rfl)) (hz0I p hp hYp θ₂ (Or.inr rfl)))
      hDs (hDw.trans (mul_le_mul_of_nonneg_left hz0t (by norm_num))) hRs
      (fun n => (hR1 n).trans hRb) (hRw.trans hRb) ?_ ?_
    · linarith
    · linarith
  ------------------------------------------------------------------
  -- Proposition 8.3, the contraction (8.12)–(8.15)
  have hcon : ∀ c c', Admissible Y δ c → Admissible Y δ c' →
      PB (fun n => T (zIn Y c) n - T (zIn Y c') n) (9 / 10 * prnorm (fun n => c n - c' n)) := by
    intro c c' hc hc'
    obtain ⟨hwin, hwnin, hwn, -, hwint⟩ := hch c c' hc hc' hpl'
    obtain ⟨-, -, hzc, -⟩ := hmY δ hδ0 hδ4 c hc hpl'
    obtain ⟨-, -, hzc', -⟩ := hmY δ hδ0 hδ4 c' hc' hpl'
    have hε : 0 ≤ prnorm (fun n => c n - c' n) := prnorm_nonneg _
    have hTw : (fun n => T (zIn Y c) n - T (zIn Y c') n) =
        T (fun n => zIn Y c n - zIn Y c' n) :=
      funext fun n => (hT.sub _ _ hzc hzc' n).symm
    rw [hTw]
    obtain ⟨hRs, hRw, hR1⟩ := hT.rem _ hwin
    obtain ⟨hDs, hDw⟩ := hDb _ hwin.1
    have hRb := hremC _ _ hwnin
    have hM : ∀ θ, (θ = θ₁ ∨ θ = θ₂) →
        0 ≤ (2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) + C₁ * δ + 1 / 1000) *
          prnorm (fun n => c n - c' n) :=
      fun θ hθ => mul_nonneg (by linarith [a_nonneg hθ, mul_pos hC₁ hδ0]) hε
    have hH : ∀ p : ℕ, p.Prime → Y < p → ∀ θ, (hθ : θ = θ₁ ∨ θ = θ₂) →
        IntHyp Y (fun n => zIn Y c n - zIn Y c' n) p θ
          ((2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) + C₁ * δ + 1 / 1000) *
            prnorm (fun n => c n - c' n)) := by
      intro p hp hYp θ hθ X h1 h2
      refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hwint p hp hYp θ hθ X h1 h2)
      split_ifs
      · exact le_rfl
      · exact abs_nonneg _
    refine PB_of_split (hT.supp _)
      (A := 1001 / 1000 * (10100 / 9801) *
        ((2 * (π ^ 4 / 90 - 1) / (θ₁ - 1 / 200) + C₁ * δ + 1 / 1000) *
            prnorm (fun n => c n - c' n) +
          (2 * (π ^ 4 / 90 - 1) / (θ₂ - 1 / 200) + C₁ * δ + 1 / 1000) *
            prnorm (fun n => c n - c' n)))
      (fun p hp hYp => hDp _ p hp hYp _ _ (hM θ₁ (Or.inl rfl)) (hM θ₂ (Or.inr rfl))
        (hH p hp hYp θ₁ (Or.inl rfl)) (hH p hp hYp θ₂ (Or.inr rfl)))
      hDs (hDw.trans (mul_le_mul_of_nonneg_left ((tsum_ind_le hwin.1).trans hwn) (by norm_num)))
      hRs (fun n => (hR1 n).trans hRb) (hRw.trans hRb) ?_ ?_
    · -- pointwise: (8.12)
      have e : 1001 / 1000 * (10100 / 9801) *
          ((2 * (π ^ 4 / 90 - 1) / (θ₁ - 1 / 200) + C₁ * δ + 1 / 1000) *
              prnorm (fun n => c n - c' n) +
            (2 * (π ^ 4 / 90 - 1) / (θ₂ - 1 / 200) + C₁ * δ + 1 / 1000) *
              prnorm (fun n => c n - c' n)) =
          (1001 / 1000 * (10100 / 9801) *
            (2 * (π ^ 4 / 90 - 1) / (θ₁ - 1 / 200) + 2 * (π ^ 4 / 90 - 1) / (θ₂ - 1 / 200)) +
            1001 / 1000 * (10100 / 9801) * 2 * (C₁ * δ + 1 / 1000)) *
            prnorm (fun n => c n - c' n) := by ring
      have hc1 : 1001 / 1000 * (10100 / 9801) *
            (2 * (π ^ 4 / 90 - 1) / (θ₁ - 1 / 200) + 2 * (π ^ 4 / 90 - 1) / (θ₂ - 1 / 200)) +
            1001 / 1000 * (10100 / 9801) * 2 * (C₁ * δ + 1 / 1000) ≤ 886 / 1000 := by
        linarith [const_812]
      have e2 : Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * (C₁ * prnorm (fun n => c n - c' n)) =
          (Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * C₁) * prnorm (fun n => c n - c' n) := by ring
      rw [e, e2]
      have := mul_le_mul_of_nonneg_right hc1 hε
      have := mul_le_mul_of_nonneg_right hR1' hε
      linarith
    · -- weighted: (8.13)
      have e2 : Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * (C₁ * prnorm (fun n => c n - c' n)) =
          (Cp * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * C₁) * prnorm (fun n => c n - c' n) := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_right hR1' hε
      have : C₁ * δ * prnorm (fun n => c n - c' n) ≤ 1 / 1000 * prnorm (fun n => c n - c' n) :=
        mul_le_mul_of_nonneg_right hC₁δ hε
      nlinarith
  ------------------------------------------------------------------
  -- `T z(c)` stays in the box
  have hself : ∀ c, Admissible Y δ c → Admissible Y δ (T (zIn Y c)) := by
    intro c hc
    rw [admissible_iff]
    refine ⟨hT.supp _, ?_⟩
    have h := hfirst.add (hcon c 0 hc hadm0)
    have hpr : prnorm (fun n => c n - (0 : ℕ → ℝ) n) ≤ δ := by
      simpa using (admissible_iff.1 hc).2.prnorm_le
    have e : (fun n => T (zIn Y 0) n + (T (zIn Y c) n - T (zIn Y 0) n)) = T (zIn Y c) := by
      funext n; ring
    rw [e] at h
    exact h.mono (by linarith)
  ------------------------------------------------------------------
  -- Proposition 9.1: successive approximation
  let u : ℕ → ℕ → ℝ := fun k => (fun c => T (zIn Y c))^[k] 0
  have husucc : ∀ k, u (k + 1) = T (zIn Y (u k)) := fun k =>
    Function.iterate_succ_apply' (fun c => T (zIn Y c)) k 0
  have hadm : ∀ k, Admissible Y δ (u k) := by
    intro k
    induction k with
    | zero => exact hadm0
    | succ k ih => rw [husucc]; exact hself _ ih
  have hstep : ∀ k, PB (fun n => u (k + 1) n - u k n) (δ / 10 * (9 / 10) ^ k) := by
    intro k
    induction k with
    | zero =>
      have e : (fun n => u (0 + 1) n - u 0 n) = T (zIn Y 0) := by
        funext n; rw [husucc]; simp [u]
      rw [e]; simpa using hfirst
    | succ k ih =>
      have h := hcon (u (k + 1)) (u k) (hadm _) (hadm _)
      have e : (fun n => u (k + 1 + 1) n - u (k + 1) n) =
          fun n => T (zIn Y (u (k + 1))) n - T (zIn Y (u k)) n := by
        funext n; rw [husucc (k + 1), husucc k]
      rw [e]
      refine h.mono ?_
      have := mul_le_mul_of_nonneg_left ih.prnorm_le (by norm_num : (0 : ℝ) ≤ 9 / 10)
      calc 9 / 10 * prnorm (fun n => u (k + 1) n - u k n) ≤ 9 / 10 * (δ / 10 * (9 / 10) ^ k) :=
            this
        _ = δ / 10 * (9 / 10) ^ (k + 1) := by ring
  have htel : ∀ k m, PB (fun n => u (k + m) n - u k n) (δ * (9 / 10) ^ k * (1 - (9 / 10) ^ m)) := by
    intro k m
    induction m with
    | zero => simpa using PB.zero
    | succ m ih =>
      have h := (hstep (k + m)).add ih
      have e : (fun n => u (k + m + 1) n - u (k + m) n + (u (k + m) n - u k n)) =
          fun n => u (k + (m + 1)) n - u k n := by
        funext n; rw [← add_assoc]; ring
      rw [e] at h
      refine h.mono (le_of_eq ?_)
      ring
  have hcau : ∀ n, CauchySeq (fun k => u k n) := fun n =>
    cauchySeq_of_le_geometric (9 / 10) (δ / 10) (by norm_num) fun k => by
      rw [Real.dist_eq, abs_sub_comm]; exact (hstep k).1 n
  let c : ℕ → ℝ := fun n => limUnder atTop (fun k => u k n)
  have hlim : ∀ n, Tendsto (fun k => u k n) atTop (𝓝 (c n)) := fun n =>
    (hcau n).tendsto_limUnder
  have hck : ∀ k, PB (fun n => c n - u k n) (δ * (9 / 10) ^ k) := by
    intro k
    refine PB.of_tendsto (F := fun m n => u m n - u k n) (fun n => (hlim n).sub_const _) ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine (htel k j).mono ?_
    have h1 : 0 ≤ δ * (9 / 10 : ℝ) ^ k := by positivity
    have h2 : 0 ≤ (9 / 10 : ℝ) ^ j := by positivity
    nlinarith
  have hcadm : Admissible Y δ c := by
    rw [admissible_iff]
    refine ⟨fun n hn => ?_,
      PB.of_tendsto hlim (Eventually.of_forall fun k => (admissible_iff.1 (hadm k)).2)⟩
    by_contra hcon'
    apply hn
    have h0 : ∀ k, u k n = 0 := fun k => by
      by_contra h
      exact hcon' ((hadm k).1 n h)
    refine tendsto_nhds_unique (hlim n) ?_
    simp only [h0]
    exact tendsto_const_nhds
  refine ⟨c, hcadm, fun n => ?_⟩
  have hbound : ∀ k, |T (zIn Y c) n - c n| ≤ 2 * δ * (9 / 10) ^ (k + 1) := by
    intro k
    have h1 := (hcon c (u k) hcadm (hadm k)).1 n
    have h2 := (hck k).prnorm_le
    have h3 := (hck (k + 1)).1 n
    rw [husucc k] at h3
    calc |T (zIn Y c) n - c n|
        ≤ |T (zIn Y c) n - T (zIn Y (u k)) n| + |T (zIn Y (u k)) n - c n| := abs_sub_le _ _ _
      _ ≤ 9 / 10 * (δ * (9 / 10) ^ k) + δ * (9 / 10) ^ (k + 1) := by
          refine add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) ?_
          rw [abs_sub_comm]; exact h3
      _ = 2 * δ * (9 / 10) ^ (k + 1) := by ring
  have hlim0 : Tendsto (fun k : ℕ => 2 * δ * (9 / 10 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using this.const_mul (2 * δ)
  have h0 : |T (zIn Y c) n - c n| ≤ 0 := ge_of_tendsto' hlim0 hbound
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end SF
