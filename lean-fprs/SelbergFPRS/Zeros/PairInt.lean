import SelbergFPRS.Zeros.Pair

/-!
# (10.2): the Mellin integral of `|Δ_x G_t|`

`∫_0^∞ |Δ_x G_t| t^{α-1} dt ≤ KG(α) q^{-α} x^{-α/2}` for `0 < x < Y` (where `Δ_x G_t = G_t(x)`),
and `≤ KG(α) q^{-α} x^{-α/2 - 0.98}` for `x ≥ Y` (Lemma 10.1, with `α = 2σ`).
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal

namespace SF.Zeros

/-- `KG(α) = Γ(α) + (K₁/4)(Γ(α+2) + Γ(α+1))`. -/
def KG (α : ℝ) : ℝ := Gamma α + K1 / 4 * (Gamma (α + 2) + Gamma (α + 1))

theorem KG_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ KG α := by
  unfold KG
  have := Gamma_pos_of_pos hα
  have := Gamma_pos_of_pos (by linarith : 0 < α + 2)
  have := Gamma_pos_of_pos (by linarith : 0 < α + 1)
  have := K1_pos
  positivity

/-- `G''(qt, x) t^{α-1}` as a sum of two gamma integrands. -/
theorem G2_mul_rpow {q x t α : ℝ} (ht : 0 < t) :
    G2 (q * t) x * t ^ (α - 1) =
      q ^ 2 / (4 * x) * (t ^ ((α + 2) - 1) * exp (-((q * √x) * t))) +
      q / (4 * x * √x) * (t ^ ((α + 1) - 1) * exp (-((q * √x) * t))) := by
  unfold G2
  rw [show (α + 2) - 1 = (α - 1) + 2 by ring, show (α + 1) - 1 = (α - 1) + 1 by ring,
    rpow_add ht, rpow_add ht, rpow_two, rpow_one,
    show -(q * t) * √x = -((q * √x) * t) by ring]
  ring

theorem lam_aux1 {q x α : ℝ} (hq : 0 < q) (hx : 0 < x) :
    q ^ 2 / (4 * x) * (q * √x) ^ (-(α + 2)) = (q * √x) ^ (-α) / (4 * x ^ 2) := by
  have hl : 0 < q * √x := mul_pos hq (sqrt_pos.2 hx)
  rw [show -(α + 2) = -α + -2 by ring, rpow_add hl, rpow_neg hl.le α, rpow_neg hl.le (2 : ℝ),
    rpow_two, mul_pow, sq_sqrt hx.le]
  field_simp

theorem lam_aux2 {q x α : ℝ} (hq : 0 < q) (hx : 0 < x) :
    q / (4 * x * √x) * (q * √x) ^ (-(α + 1)) = (q * √x) ^ (-α) / (4 * x ^ 2) := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ x = s ^ 2 := ⟨√x, sqrt_pos.2 hx, (sq_sqrt hx.le).symm⟩
  rw [sqrt_sq hs0.le]
  have hl : 0 < q * s := mul_pos hq hs0
  rw [show -(α + 1) = -α + -1 by ring, rpow_add hl, rpow_neg_one]
  field_simp

/-- (10.2) for `x ≥ Y`. -/
theorem lint_Del_above {Y : ℕ} (hY : GoodY Y) {x α : ℝ} (hx : (Y : ℝ) ≤ x) (hα : 0 < α) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1)) ≤
      ENNReal.ofReal (KG α * qY Y ^ (-α) * x ^ (-α / 2 - 49 / 50)) := by
  have hx0 : 0 < x := hY.Ypos.trans_le hx
  have hq := hY.qpos
  set q := qY Y with hqdef
  set l := q * √x with hldef
  have hlpos : 0 < l := mul_pos hq (sqrt_pos.2 hx0)
  set A := q ^ 2 / (4 * x)
  set B := q / (4 * x * √x)
  let g : ℝ → ℝ := fun t => K1 * hl x ^ 2 * (A * (t ^ ((α + 2) - 1) * exp (-(l * t))) +
    B * (t ^ ((α + 1) - 1) * exp (-(l * t))))
  have hi2 := gamma_integrableOn (by linarith : 0 < α + 2) hlpos
  have hi1 := gamma_integrableOn (by linarith : 0 < α + 1) hlpos
  have hgi : IntegrableOn g (Ioi 0) := ((hi2.const_mul A).add (hi1.const_mul B)).const_mul _
  have hK := K1_pos
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hg0 : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t ht => by
    have ht0 : 0 < t := ht
    positivity
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1)) ≤ ENNReal.ofReal (g t) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have h1 := Del_le_taylor hY hx ht0.le
    calc |Del Y x t| * t ^ (α - 1) ≤ K1 * hl x ^ 2 * G2 (q * t) x * t ^ (α - 1) :=
          mul_le_mul_of_nonneg_right h1 (rpow_nonneg ht0.le _)
      _ = g t := by rw [mul_assoc, G2_mul_rpow ht0]
  have hval : ∫ t in Ioi (0 : ℝ), g t =
      K1 * hl x ^ 2 * (Gamma (α + 2) + Gamma (α + 1)) * (l ^ (-α) / (4 * x ^ 2)) := by
    simp only [g]
    rw [integral_const_mul, integral_add (hi2.const_mul A) (hi1.const_mul B), integral_const_mul,
      integral_const_mul, gamma_integral (by linarith) hlpos, gamma_integral (by linarith) hlpos]
    have e1 := lam_aux1 (α := α) hq hx0
    have e2 := lam_aux2 (α := α) hq hx0
    rw [← hldef] at e1 e2
    calc K1 * hl x ^ 2 * (A * (Gamma (α + 2) * l ^ (-(α + 2))) +
          B * (Gamma (α + 1) * l ^ (-(α + 1))))
        = K1 * hl x ^ 2 * (Gamma (α + 2) * (A * l ^ (-(α + 2))) +
          Gamma (α + 1) * (B * l ^ (-(α + 1)))) := by ring
      _ = _ := by rw [e1, e2]; ring
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1))
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (g t) := setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (∫ t in Ioi (0 : ℝ), g t) :=
        (ofReal_integral_eq_lintegral_ofReal hgi
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hg0))).symm
    _ ≤ ENNReal.ofReal (KG α * qY Y ^ (-α) * x ^ (-α / 2 - 49 / 50)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hval, hldef, lam_rpow hq hx0]
        have hh := hY.hl_sq_le hx
        have hG2 := Gamma_pos_of_pos (by linarith : 0 < α + 2)
        have hG1 := Gamma_pos_of_pos (by linarith : 0 < α + 1)
        have hG0 := Gamma_pos_of_pos hα
        have hxe : x ^ (51 / 50 : ℝ) / (4 * x ^ 2) = x ^ (-(49 / 50) : ℝ) / 4 := by
          rw [show (-(49 / 50) : ℝ) = 51 / 50 - 2 by norm_num, rpow_sub hx0, rpow_two]
          field_simp
        have hsplit : x ^ (-α / 2 - 49 / 50) = x ^ (-α / 2) * x ^ (-(49 / 50) : ℝ) := by
          rw [← rpow_add hx0]; ring_nf
        rw [hsplit]
        have hq' : 0 ≤ q ^ (-α) := rpow_nonneg hq.le _
        have hxa : 0 ≤ x ^ (-α / 2) := rpow_nonneg hx0.le _
        calc K1 * hl x ^ 2 * (Gamma (α + 2) + Gamma (α + 1)) *
              (q ^ (-α) * x ^ (-α / 2) / (4 * x ^ 2))
            = K1 * (Gamma (α + 2) + Gamma (α + 1)) * (q ^ (-α) * x ^ (-α / 2)) *
              (hl x ^ 2 / (4 * x ^ 2)) := by ring
          _ ≤ K1 * (Gamma (α + 2) + Gamma (α + 1)) * (q ^ (-α) * x ^ (-α / 2)) *
              (x ^ (51 / 50 : ℝ) / (4 * x ^ 2)) := by
            gcongr
          _ = K1 / 4 * (Gamma (α + 2) + Gamma (α + 1)) * q ^ (-α) *
              (x ^ (-α / 2) * x ^ (-(49 / 50) : ℝ)) := by rw [hxe]; ring
          _ ≤ KG α * q ^ (-α) * (x ^ (-α / 2) * x ^ (-(49 / 50) : ℝ)) := by
            gcongr
            unfold KG; linarith

/-- (10.2) below `Y`, where `Δ_x G_t = G_t(x)`: an exact gamma integral. -/
theorem lint_Del_below {Y : ℕ} (hY : GoodY Y) {x α : ℝ} (hx0 : 0 < x) (hx : x < Y)
    (hα : 0 < α) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1)) =
      ENNReal.ofReal (Gamma α * (qY Y ^ (-α) * x ^ (-α / 2))) := by
  have hq := hY.qpos
  have hlpos : 0 < qY Y * √x := mul_pos hq (sqrt_pos.2 hx0)
  have hgi := gamma_integrableOn hα hlpos
  rw [← lam_rpow hq hx0, ← gamma_integral hα hlpos,
    ofReal_integral_eq_lintegral_ofReal hgi
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
        have ht0 : 0 < (t : ℝ) := ht
        positivity))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < (t : ℝ) := ht
  rw [Del_below hx, Gt_eq, abs_of_pos (exp_pos _), ← ENNReal.ofReal_mul (exp_pos _).le, mul_comm,
    show -(qY Y * t) * √x = -(qY Y * √x * t) by ring]

/-- (10.2) in the form used below: for `0 < x`, with the case split at `Y`. -/
theorem lint_Del_le {Y : ℕ} (hY : GoodY Y) {x α : ℝ} (hx0 : 0 < x) (hα : 0 < α) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1)) ≤
      ENNReal.ofReal (KG α * qY Y ^ (-α) *
        (if x < Y then x ^ (-α / 2) else x ^ (-α / 2 - 49 / 50))) := by
  split_ifs with hx
  · rw [lint_Del_below hY hx0 hx hα]
    apply ENNReal.ofReal_le_ofReal
    have : Gamma α ≤ KG α := by
      unfold KG
      have := Gamma_pos_of_pos (by linarith : 0 < α + 2)
      have := Gamma_pos_of_pos (by linarith : 0 < α + 1)
      have := K1_pos
      have : 0 ≤ K1 / 4 * (Gamma (α + 2) + Gamma (α + 1)) := by positivity
      linarith
    have h1 : 0 ≤ qY Y ^ (-α) * x ^ (-α / 2) := by
      have := hY.qpos; positivity
    nlinarith
  · exact lint_Del_above hY (not_lt.1 hx) hα

/-- The range of exponents used: `α = 2σ'` with `0.43 ≤ σ' ≤ 0.57`. -/
structure AlphaOK (α : ℝ) : Prop where
  lo : 43 / 50 ≤ α
  hi : α ≤ 57 / 50

theorem AlphaOK.pos {α : ℝ} (h : AlphaOK α) : 0 < α := by have := h.lo; linarith

/-- Weighted form of (10.2) for every `x > 0`: `≤ KG(α) q^{-α} Y^{κ-α/2} x^{-κ}`. -/
theorem lint_Del_w {Y : ℕ} (hY : GoodY Y) {x α : ℝ} (hx0 : 0 < x) (hα : AlphaOK α) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1)) ≤
      ENNReal.ofReal (KG α * qY Y ^ (-α) * ((Y : ℝ) ^ (κ - α / 2) * x ^ (-κ))) := by
  refine (lint_Del_le hY hx0 hα.pos).trans (ENNReal.ofReal_le_ofReal ?_)
  have hKq : 0 ≤ KG α * qY Y ^ (-α) := mul_nonneg (KG_nonneg hα.pos) (rpow_nonneg hY.qpos.le _)
  refine mul_le_mul_of_nonneg_left ?_ hKq
  have hYp := hY.Ypos
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast hY.pos
  have hlo := hα.lo
  have hhi := hα.hi
  split_ifs with hx
  · rw [show -α / 2 = (κ - α / 2) + -κ by ring, rpow_add hx0]
    gcongr
    unfold κ; linarith
  · rw [show -α / 2 - 49 / 50 = (κ - α / 2 - 49 / 50) + -κ by ring, rpow_add hx0]
    have hYx : (Y : ℝ) ≤ x := not_lt.1 hx
    gcongr
    calc x ^ (κ - α / 2 - 49 / 50) ≤ (Y : ℝ) ^ (κ - α / 2 - 49 / 50) :=
          rpow_le_rpow_of_nonpos hYp hYx (by unfold κ; linarith)
      _ ≤ (Y : ℝ) ^ (κ - α / 2) := rpow_le_rpow_of_exponent_le hY1 (by linarith)

/-- Weighted form of (10.2) for `x ≥ Y`: `≤ KG(α) q^{-α} Y^{κ-α/2-0.98} x^{-κ}`. -/
theorem lint_Del_w' {Y : ℕ} (hY : GoodY Y) {x α : ℝ} (hx : (Y : ℝ) ≤ x) (hα : AlphaOK α) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1)) ≤
      ENNReal.ofReal (KG α * qY Y ^ (-α) * ((Y : ℝ) ^ (κ - α / 2 - 49 / 50) * x ^ (-κ))) := by
  have hx0 : 0 < x := hY.Ypos.trans_le hx
  refine (lint_Del_above hY hx hα.pos).trans (ENNReal.ofReal_le_ofReal ?_)
  have hKq : 0 ≤ KG α * qY Y ^ (-α) := mul_nonneg (KG_nonneg hα.pos) (rpow_nonneg hY.qpos.le _)
  refine mul_le_mul_of_nonneg_left ?_ hKq
  have hlo := hα.lo
  rw [show -α / 2 - 49 / 50 = (κ - α / 2 - 49 / 50) + -κ by ring, rpow_add hx0]
  apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hx0.le _)
  exact rpow_le_rpow_of_nonpos hY.Ypos hx (by unfold κ; linarith)

end SF.Zeros
