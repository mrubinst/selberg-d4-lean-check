import SelbergD4.Zeros.Basic

/-!
# Lemma 10.1 at real `σ`: integrating a pair

For `x ≥ Y`, Taylor's theorem (4.8) with the second derivative (10.3) of `G_t(u) = exp(-c √u)`,
`c = q t`, bounds `Δ_x G_t`; integrating against `t^{α-1} dt` gives (10.2) with `α = 2σ`.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal

namespace SD4.Zeros

/-- The facts from Dop used in this module, for one value of `Y`. -/
structure GoodY (Y : ℕ) : Prop where
  pos : 1 ≤ Y
  hl_le : ∀ x : ℝ, (Y : ℝ) ≤ x → hl x ≤ x ^ θ₂
  taylor : ∀ x : ℝ, (Y : ℝ) ≤ x → ∀ (φ φ' φ'' : ℝ → ℝ) (M : ℝ),
      (∀ u ∈ Set.Icc x (x + 101 * hl x),
        HasDerivAt φ (φ' u) u ∧ HasDerivAt φ' (φ'' u) u ∧ |φ'' u| ≤ M) →
      |φ x - Dapp Y x (fun p => φ p)| ≤ 1 / 2 * (101 * hl x) ^ 2 * (101 / 99) * M

theorem eventually_goodY : ∀ᶠ Y : ℕ in atTop, GoodY Y := by
  filter_upwards [Dw_props, taylor_D, eventually_ge_atTop 1] with Y h1 h2 h3
  exact ⟨h3, fun x hx => (h1 x hx).2.1, h2⟩

theorem GoodY.Ypos {Y : ℕ} (hY : GoodY Y) : (0 : ℝ) < Y := by
  have := hY.pos; exact_mod_cast this

theorem GoodY.qpos {Y : ℕ} (hY : GoodY Y) : 0 < qY Y := qY_pos (by have := hY.pos; omega)

theorem hl_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hl x := rpow_nonneg hx _

/-- `h² ≤ x^{1.02}` for `x ≥ Y`. -/
theorem GoodY.hl_sq_le {Y : ℕ} (hY : GoodY Y) {x : ℝ} (hx : (Y : ℝ) ≤ x) :
    hl x ^ 2 ≤ x ^ (51 / 50 : ℝ) := by
  have hx0 : 0 ≤ x := hY.Ypos.le.trans hx
  calc hl x ^ 2 ≤ (x ^ θ₂) ^ 2 := pow_le_pow_left₀ (hl_nonneg hx0) (hY.hl_le x hx) 2
    _ = x ^ (51 / 50 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul hx0]; unfold θ₂; norm_num

/-! ### Derivatives of `u ↦ exp(-c √u)` (10.3) -/

/-- `G'(u)`. -/
def G1 (c u : ℝ) : ℝ := -(c / (2 * √u)) * exp (-c * √u)

/-- `G''(u) = u^{-2} (w + w²)/4 e^{-w}`, `w = c √u` (10.3). -/
def G2 (c u : ℝ) : ℝ := (c ^ 2 / (4 * u) + c / (4 * u * √u)) * exp (-c * √u)

theorem hasDerivAt_G0 (c : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v => exp (-c * √v)) (G1 c u) u := by
  have h := ((hasDerivAt_sqrt hu.ne').const_mul (-c)).exp
  convert h using 1
  unfold G1; ring

theorem hasDerivAt_G1 (c : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G1 c) (G2 c u) u := by
  have hs := hasDerivAt_sqrt hu.ne'
  have hsu : 0 < √u := sqrt_pos.2 hu
  have h1 : HasDerivAt (fun v => c / (2 * √v)) ((0 * (2 * √u) - c * (2 * (1 / (2 * √u)))) /
      (2 * √u) ^ 2) u :=
    (hasDerivAt_const u c).div (hs.const_mul 2) (by positivity)
  have h := h1.neg.mul (hasDerivAt_G0 c hu)
  have hfun : (G1 c) = (fun v => -(c / (2 * √v)) * exp (-c * √v)) := rfl
  rw [hfun]
  convert h using 1
  unfold G1 G2
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ u = s ^ 2 := ⟨√u, hsu, (sq_sqrt hu.le).symm⟩
  simp only [Pi.neg_apply]
  rw [sqrt_sq hs0.le]
  field_simp
  ring

theorem G2_nonneg {c u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) : 0 ≤ G2 c u := by
  unfold G2; positivity

theorem G2_anti {c x u : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hxu : x ≤ u) : G2 c u ≤ G2 c x := by
  unfold G2
  have hu : 0 < u := hx.trans_le hxu
  have hs : √x ≤ √u := sqrt_le_sqrt hxu
  have hsx : 0 < √x := sqrt_pos.2 hx
  have h1 : c ^ 2 / (4 * u) ≤ c ^ 2 / (4 * x) :=
    div_le_div_of_nonneg_left (sq_nonneg c) (by positivity) (by linarith)
  have h2 : c / (4 * u * √u) ≤ c / (4 * x * √x) :=
    div_le_div_of_nonneg_left hc (by positivity)
      (by have := mul_le_mul hxu hs hsx.le hu.le; nlinarith)
  have h3 : exp (-c * √u) ≤ exp (-c * √x) := exp_le_exp.2 (by nlinarith)
  exact mul_le_mul (add_le_add h1 h2) h3 (exp_pos _).le (by positivity)

/-- `G''(x) ≤ 2 / (c x² √x)`, from `(w³ + w²) e^{-w} ≤ 8`. -/
theorem G2_le {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : G2 c x ≤ 2 / (c * x ^ 2 * √x) := by
  obtain ⟨s, hs0, rfl⟩ : ∃ s, 0 < s ∧ x = s ^ 2 := ⟨√x, sqrt_pos.2 hx, (sq_sqrt hx.le).symm⟩
  unfold G2
  rw [sqrt_sq hs0.le]
  set w := c * s with hw
  have hw0 : 0 ≤ w := by positivity
  have e3 : w ^ 3 / 6 ≤ exp w := by
    have := pow_div_factorial_le_exp w hw0 3; simpa [Nat.factorial] using this
  have e2 : w ^ 2 / 2 ≤ exp w := by
    have := pow_div_factorial_le_exp w hw0 2; simpa [Nat.factorial] using this
  have hE : exp (-c * s) = (exp w)⁻¹ := by rw [← exp_neg, hw, neg_mul]
  rw [hE, le_div_iff₀ (by positivity)]
  have hpos := exp_pos w
  have key : (c ^ 2 / (4 * s ^ 2) + c / (4 * s ^ 2 * s)) * (exp w)⁻¹ * (c * (s ^ 2) ^ 2 * s) =
      (w ^ 3 + w ^ 2) / 4 / exp w := by
    rw [hw]; field_simp
  rw [key, div_le_iff₀ hpos]
  nlinarith

/-! ### Taylor's bound for the pair -/

/-- `K₁ = ½ · 101² · 101/99`, the constant of (4.8). -/
def K1 : ℝ := 1 / 2 * 101 ^ 2 * (101 / 99)

theorem K1_pos : 0 < K1 := by unfold K1; norm_num

theorem Del_eq (Y : ℕ) (x t : ℝ) :
    Del Y x t = (fun v => exp (-(qY Y * t) * √v)) x -
      Dapp Y x (fun p => (fun v => exp (-(qY Y * t) * √v)) (p : ℝ)) := by
  simp only [Del, Gt_eq]

/-- (4.8) applied to `G_t`: `|Δ_x G_t| ≤ K₁ h² G''(x)` for `x ≥ Y`. -/
theorem Del_le_taylor {Y : ℕ} (hY : GoodY Y) {x t : ℝ} (hx : (Y : ℝ) ≤ x) (ht : 0 ≤ t) :
    |Del Y x t| ≤ K1 * hl x ^ 2 * G2 (qY Y * t) x := by
  have hx0 : 0 < x := hY.Ypos.trans_le hx
  have hc : 0 ≤ qY Y * t := mul_nonneg hY.qpos.le ht
  rw [Del_eq]
  have := hY.taylor x hx (fun v => exp (-(qY Y * t) * √v)) (G1 (qY Y * t)) (G2 (qY Y * t))
    (G2 (qY Y * t) x) (fun u hu => by
      have hu0 : 0 < u := hx0.trans_le hu.1
      refine ⟨hasDerivAt_G0 _ hu0, hasDerivAt_G1 _ hu0, ?_⟩
      rw [abs_of_nonneg (G2_nonneg hc hu0)]
      exact G2_anti hc hx0 hu.1)
  refine this.trans (le_of_eq ?_)
  unfold K1; ring

/-- Pointwise bound used for summability: `|Δ_x G_t| ≤ (2 K₁ / (q t)) x^{-κ}` for `x ≥ Y`. -/
theorem Del_le_pt {Y : ℕ} (hY : GoodY Y) {x t : ℝ} (hx : (Y : ℝ) ≤ x) (ht : 0 < t) :
    |Del Y x t| ≤ 2 * K1 / (qY Y * t) * x ^ (-κ) := by
  have hx0 : 0 < x := hY.Ypos.trans_le hx
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hY.pos) hx
  have hc : 0 < qY Y * t := mul_pos hY.qpos ht
  have h1 := Del_le_taylor hY hx ht.le
  have h2 := G2_le hc hx0
  have h3 := hY.hl_sq_le hx
  have hK := K1_pos
  calc |Del Y x t| ≤ K1 * x ^ (51 / 50 : ℝ) * (2 / (qY Y * t * x ^ 2 * √x)) :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 hK.le) h2 (G2_nonneg hc.le hx0)
          (by positivity))
    _ = 2 * K1 / (qY Y * t) * x ^ (51 / 50 - 2 - 1 / 2 : ℝ) := by
        rw [rpow_sub hx0, rpow_sub hx0, rpow_two, sqrt_eq_rpow]
        field_simp
    _ ≤ 2 * K1 / (qY Y * t) * x ^ (-κ) := by
        gcongr
        unfold κ; norm_num

end SD4.Zeros
