import SelbergFPRS.Change.Initial
import SelbergFPRS.Change.Weighted
import SelbergFPRS.Change.Cubes
import SelbergFPRS.Change.Interval

/-!
# Change module: auxiliary facts for the assembly

* Shiu's theorem on the intervals `(X - p^θ, X]` of (8.5);
* "for large `Y`" facts: `P = Y^{4/5}` is large, the block has small weighted mass
  `∑_{q ∈ 𝒫} q^{-κ} ≤ 1` (from `#𝒫 ≤ P^{3/5} + 1`), `Y^{-1/4} → 0`.
-/

noncomputable section
open Real Finset Filter
open scoped Classical

namespace SF
namespace ChangeAux

lemma theta_ge {θ : ℝ} (hθ : θ = θ₁ ∨ θ = θ₂) : 8 / 25 ≤ θ := by
  rcases hθ with rfl | rfl <;> norm_num [θ₁, θ₂]

lemma theta_le {θ : ℝ} (hθ : θ = θ₁ ∨ θ = θ₂) : θ ≤ 51 / 100 := by
  rcases hθ with rfl | rfl <;> norm_num [θ₁, θ₂]

/-- Shiu's theorem (2.4) on the intervals of (8.5). -/
lemma shiu_interval {CS X₀ : ℝ} (hCS : 0 ≤ CS)
    (hshiu : ∀ (P : ℝ) (S : ℕ → Prop) (f : ℕ → ℕ → ℝ), LocMaj P S f →
      ∀ X H : ℝ, X₀ ≤ X → X ^ ((1 : ℝ) / 4) ≤ H → H ≤ X →
        ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n ≤ CS * H / Real.log X)
    {P : ℝ} {S : ℕ → Prop} {f : ℕ → ℕ → ℝ} (hf : LocMaj P S f) {p : ℕ}
    (hp : max (2 * X₀) 4 ≤ (p : ℝ)) {θ : ℝ} (hθ : θ = θ₁ ∨ θ = θ₂) {X : ℝ}
    (hX1 : (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ) (hX2 : X ≤ p) :
    ∑ n ∈ Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, mf f n ≤ 2 * CS * (p : ℝ) ^ θ / Real.log p := by
  have hp4 : (4 : ℝ) ≤ p := (le_max_right _ _).trans hp
  have hpX : 2 * X₀ ≤ p := (le_max_left _ _).trans hp
  have hH0 : 0 ≤ (p : ℝ) ^ θ := Real.rpow_nonneg (by linarith) _
  have hXp : (p : ℝ) / 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have h1 : X ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ^ θ :=
    (Real.rpow_le_rpow hX0.le hX2 (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [theta_ge hθ]))
  have hsum := hshiu P S f hf X ((p : ℝ) ^ θ) (by linarith) h1 (by linarith)
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have hlogX : (1 / 2) * Real.log p ≤ Real.log X := by
    have e1 : Real.log ((p : ℝ) / 2) ≤ Real.log X := Real.log_le_log (by linarith) hXp
    have e2 : Real.log ((p : ℝ) / 2) = Real.log p - Real.log 2 := Real.log_div (by linarith)
      (by norm_num)
    have e3 : 2 * Real.log 2 ≤ Real.log p := by
      have e4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [← e4]; exact Real.log_le_log (by norm_num) hp4
    linarith
  have hlogX0 : 0 < Real.log X := by linarith
  refine hsum.trans ?_
  rw [div_le_div_iff₀ hlogX0 hlogp]
  have := mul_le_mul_of_nonneg_left hlogX (mul_nonneg hCS hH0)
  nlinarith

lemma ev_P_ge (B : ℝ) : ∀ᶠ Y : ℕ in atTop, B ≤ Pr Y := by
  have h : Tendsto (fun Y : ℕ => Pr Y) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop
  exact h.eventually_ge_atTop B

lemma ev_real_ge (B : ℝ) : ∀ᶠ Y : ℕ in atTop, B ≤ (Y : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually_ge_atTop B

lemma ev_quarter (a : ℝ) (ha : 0 < a) : ∀ᶠ Y : ℕ in atTop, (Y : ℝ) ^ (-(1 / 4 : ℝ)) * Z3 ≤ a := by
  have h : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (-(1 / 4 : ℝ)) * Z3) atTop (nhds (0 * Z3)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).mul_const Z3
  rw [zero_mul] at h
  exact h.eventually (ge_mem_nhds ha)

lemma block_card_le (Y : ℕ) : ((block Y).card : ℝ) ≤ Pr Y ^ ((3 : ℝ) / 5) + 1 := by
  set P := Pr Y
  have hP0 : 0 ≤ P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hb0 : 0 ≤ P ^ ((3 : ℝ) / 5) := Real.rpow_nonneg hP0 _
  have h1 : (block Y).card ≤ (Ioc ⌊P⌋₊ ⌊P + P ^ ((3 : ℝ) / 5)⌋₊).card :=
    card_filter_le _ _
  rw [Nat.card_Ioc] at h1
  have hmono : ⌊P⌋₊ ≤ ⌊P + P ^ ((3 : ℝ) / 5)⌋₊ := Nat.floor_le_floor (by linarith)
  have h2 : ((⌊P + P ^ ((3 : ℝ) / 5)⌋₊ - ⌊P⌋₊ : ℕ) : ℝ) ≤ P ^ ((3 : ℝ) / 5) + 1 := by
    rw [Nat.cast_sub hmono]
    have := Nat.floor_le (show 0 ≤ P + P ^ ((3 : ℝ) / 5) by linarith)
    have := Nat.lt_floor_add_one P
    linarith
  exact (Nat.cast_le.2 h1).trans h2

lemma ev_hbsum : ∀ᶠ Y : ℕ in atTop, ∑ q ∈ block Y, xw q ≤ 1 := by
  filter_upwards [block_mem, ev_P_ge 16] with Y hmem hP
  set P := Pr Y
  have hP0 : 0 < P := by linarith
  have hxw : ∀ q ∈ block Y, xw q ≤ P ^ (-κ) := fun q hq =>
    Real.rpow_le_rpow_of_nonpos hP0 (hmem q hq).2.1.le (by unfold κ; norm_num)
  have hκ0 : 0 ≤ P ^ (-κ) := Real.rpow_nonneg hP0.le _
  have h1 : P ^ ((3 : ℝ) / 5) + 1 ≤ 2 * P ^ ((3 : ℝ) / 5) := by
    have : 1 ≤ P ^ ((3 : ℝ) / 5) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have h2 : 2 * P ^ ((3 : ℝ) / 5) * P ^ (-κ) ≤ 1 := by
    have e : P ^ ((3 : ℝ) / 5) * P ^ (-κ) = (P ^ ((199 : ℝ) / 500))⁻¹ := by
      rw [← Real.rpow_add hP0, ← Real.rpow_neg hP0.le]; unfold κ; norm_num
    have h16 : (2 : ℝ) ≤ P ^ ((199 : ℝ) / 500) := by
      have a1 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]; norm_num
      calc (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := a1.symm
        _ ≤ P ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hP (by norm_num)
        _ ≤ P ^ ((199 : ℝ) / 500) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [mul_assoc, e]
    rw [mul_inv_le_iff₀ (by linarith)]; linarith
  calc ∑ q ∈ block Y, xw q ≤ ∑ q ∈ block Y, P ^ (-κ) := sum_le_sum hxw
    _ = (block Y).card * P ^ (-κ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (P ^ ((3 : ℝ) / 5) + 1) * P ^ (-κ) :=
        mul_le_mul_of_nonneg_right (block_card_le Y) hκ0
    _ ≤ 2 * P ^ ((3 : ℝ) / 5) * P ^ (-κ) := mul_le_mul_of_nonneg_right h1 hκ0
    _ ≤ 1 := h2

/-- Elements of the interval are positive. -/
lemma Ioc_ne_zero {a b n : ℕ} (hn : n ∈ Ioc a b) : n ≠ 0 := by
  have := (mem_Ioc.1 hn).1; omega

end ChangeAux
end SF
