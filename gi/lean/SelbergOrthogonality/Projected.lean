module

public import SelbergOrthogonality.Sampler
public import SelbergOrthogonality.Radial
public import SelbergOrthogonality.ErrorBound
public import Mathlib.Tactic.LinearCombination
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Effect of quadrature on the radial kernel -/

noncomputable section
open Real Filter MeasureTheory
namespace Selberg

namespace Mode

def ρ (d : Mode) := d.k * d.β
def τ (d : Mode) := d.k - 2 * d.ρ
def gain (d : Mode) := d.δ * d.order
def omega (d : Mode) (Y x : ℝ) := x ^ (-d.β) * if Y ≤ x then x ^ (-d.gain) else 1

variable (d : Mode)
theorem ρ_pos : 0 < d.ρ := mul_pos d.k_pos d.β_pos
theorem τ_pos : 0 < d.τ := by cases d <;> norm_num [τ,ρ,k,β]
theorem gain_pos : 0 < d.gain := mul_pos d.δ_pos (Nat.cast_pos.mpr d.order_pos)
theorem omega_pos (Y : ℝ) {x : ℝ} (hx : 0 < x) : 0 < d.omega Y x := by
  unfold omega
  split <;> positivity

theorem decay_zero : JDecay d.k d.ρ := by
  cases d with
  | large =>
    convert J_decay 1 (r := 0) (k := 101/2) (.inl rfl) (by norm_num) using 1 <;> norm_num [ρ,k,β]
  | small =>
    convert J_decay 5 (r := 1/2) (k := 25/2) (.inr rfl) (by norm_num) using 1 <;> norm_num [ρ,k,β]

theorem decay_order : JDecay (d.k + d.order) (d.ρ + d.order) := by
  cases d with
  | large =>
    convert J_decay 41 (r := 0) (k := 101/2+40) (.inl rfl) (by norm_num) using 1 <;>
      norm_num [ρ,k,β,order]
  | small =>
    convert J_decay 6 (r := 1/2) (k := 25/2+1) (.inr rfl) (by norm_num) using 1 <;>
      norm_num [ρ,k,β,order]

theorem scale_eq {q x y : ℝ} (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) :
    q ^ d.k * (q^2 * y^d.α * x^d.α) ^ (-d.ρ) =
      q ^ d.τ * x ^ (-d.β) * y ^ (-d.β) := by
  have hr : d.α * (-d.ρ) = -d.β := by
    rw [α,ρ,mul_neg,inv_mul_cancel_left₀ d.k_pos.ne']
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by positivity) (by positivity),
    ← rpow_mul hy.le, ← rpow_mul hx.le,hr,← rpow_natCast_mul hq.le,
    Nat.cast_ofNat, mul_neg, τ, rpow_sub hq,rpow_neg hq.le]
  ring

theorem kernel_arg (q x y : ℝ) : kernel d.k q x y =
    q ^ d.k / d.k * J d.k (q^2 * y^d.α * x^d.α) := by
  rw [kernel,Mode.α,mul_right_comm (q^2)]

theorem scaled_gap {x p z : ℝ} (hx : 0 < x) (hp : x < p) (hu : p ≤ 4*x)
    (hz : 0 < z) (hs : p-x ≤ d.spread * d.width x) :
    ((z * p^d.α - z * x^d.α) / (z*x^d.α))^d.order ≤
      d.spread^d.order * x ^ (-d.gain) := by
  have hh := relative_gap hx hp hu hz d.α_pos d.α_le hs
  have hl := mul_lt_mul_of_pos_left (rpow_lt_rpow hx.le hp d.α_pos) hz
  apply le_trans (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hl.le) (by positivity)) hh d.order)
  rw [mul_pow,d.width_eq hx,gain,rpow_neg hx.le, rpow_mul_natCast hx.le]
  rw [show x / x ^ d.δ / x = (x ^ d.δ)⁻¹ by field_simp, inv_pow]

end Mode

namespace Sampler
variable {d : Mode} {Y : ℝ} (A : Sampler d Y)

def K (q x y : ℝ) := kernel d.k q x y - ∑' p : ℕ, A.D x p * kernel d.k q p y

def residual (z x : ℝ) :=
  J d.k (z * x^d.α) - ∑' p : ℕ, A.D x p * J d.k (z * (p:ℝ)^d.α)

theorem K_eq (q x y : ℝ) :
    A.K q x y = q ^ d.k / d.k * A.residual (q^2*y^d.α) x := by
  simp only [K,Mode.kernel_arg d,residual,mul_sub,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro p
  ring

theorem residual_bound (d : Mode) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : ℝ} (A : Sampler d Y), ∀ x z : ℝ, Y ≤ x → 0 < z →
      |A.residual z x| ≤ C * (z*x^d.α)^(-d.ρ) * x^(-d.gain) := by
  obtain ⟨B,hB,h⟩ := JDecay.approx d.order_pos d.k_pos d.ρ_pos.le d.decay_order
  have hs := d.spread_pos
  have hv := d.variation_pos
  refine ⟨d.variation * B * d.spread^d.order,by positivity,fun {Y} A x z hx hz => ?_⟩
  have hx₀ := A.base_pos.trans_le hx
  let C := B * (z*x^d.α)^(-d.ρ) * (d.spread^d.order * x^(-d.gain))
  have hC : 0 < C := by unfold C; positivity
  let P (p : ℕ) := polyApprox (J d.k) d.order (z*x^d.α) (z*(p:ℝ)^d.α)
  let F (p : ℕ) := J d.k (z*(p:ℝ)^d.α)
  have h₁ : Summable (fun p => A.D x p * P p) :=
    A.prime_sum (x := x) (fun _ h => by rw [h,zero_mul])
  have h₂ : Summable (fun p => A.D x p * F p) :=
    A.prime_sum (x := x) (fun _ h => by rw [h,zero_mul])
  have h₃ : Summable (fun p => |A.D x p|) :=
    A.prime_sum (x := x) (fun _ h => by rw [h,abs_zero])
  have h₄ : A.residual z x = ∑' p, (A.D x p * P p - A.D x p * F p) := by
    rw [h₁.tsum_sub h₂]
    exact congrArg (fun u => u - ∑' p, A.D x p * F p) (A.poly hx z (J d.k)).symm
  rw [h₄,← Real.norm_eq_abs]
  apply le_trans (norm_tsum_le_tsum_norm (h₁.sub h₂).norm)
  calc
    _ ≤ ∑' p, |A.D x p| * C := by
      apply (h₁.sub h₂).norm.tsum_le_tsum _ (h₃.mul_right C)
      intro p
      by_cases hp : A.D x p = 0
      · simp [hp]
      obtain ⟨_,_,_,hpx,hu,hg⟩ := A.loc hp
      have h' := h (z*x^d.α) (z*(p:ℝ)^d.α) (by positivity)
        (mul_lt_mul_of_pos_left (rpow_lt_rpow hx₀.le hpx d.α_pos) hz)
      rw [Real.norm_eq_abs, ← mul_sub,abs_mul,abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_left
        (d.scaled_gap hx₀ hpx hu hz hg.le) (by positivity))) (abs_nonneg _)
    _ ≤ d.variation * C := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (A.variation x) hC.le
    _ = _ := by unfold C; ring

theorem K_bound (d : Mode) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : ℝ} (A : Sampler d Y), ∀ q x y : ℝ, 0 < q → 0 < x → 0 < y →
      |A.K q x y| ≤ C * q ^ d.τ * d.omega Y x * y ^ (-d.β) := by
  obtain ⟨C,hC,h⟩ := residual_bound d
  obtain ⟨B,hB,h'⟩ := d.decay_zero
  have hk := d.k_pos
  refine ⟨(C+B)/d.k,by positivity,fun {Y} A q x y hq hx hy => ?_⟩
  let z := q^2*y^d.α
  have hz : 0 < z := by unfold z; positivity
  have hv : 0 < z*x^d.α := by positivity
  have he : |A.residual z x| ≤ (C+B) * (z*x^d.α)^(-d.ρ) *
      (if Y ≤ x then x ^ (-d.gain) else 1) := by
    split
    next hY =>
      exact (h A _ _ hY hz).trans (by gcongr; linarith)
    next hY =>
      have hD (p : ℕ) : A.D x p = 0 := by
        by_contra hD
        exact hY (A.loc hD).1
      simp only [residual,hD,zero_mul,tsum_zero,sub_zero,mul_one]
      rw [rpow_neg hv.le,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact (h' _ hv).trans (le_add_of_nonneg_left hC.le)
  rw [A.K_eq,abs_mul,abs_of_pos (by positivity : 0 < q^d.k / d.k)]
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ q^d.k / d.k))
  unfold Mode.omega
  have hs : q ^ d.k * (z*x^d.α)^(-d.ρ) =
      q ^ d.τ * x ^ (-d.β) * y ^ (-d.β) := d.scale_eq hq hx hy
  exact le_of_eq (by
    linear_combination (C+B) / d.k * (if Y ≤ x then x ^ (-d.gain) else 1) * hs)

theorem K_measurable (q : ℝ) : Measurable (fun z : ℝ × ℝ => A.K q z.1 z.2) := by
  have hJ := (J_differentiable d.k_pos).continuous.measurable
  have hX := (continuous_rpow_const d.α_pos.le).measurable
  apply Measurable.sub
  · exact measurable_const.mul (hJ.comp
      ((measurable_const.mul (hX.comp measurable_fst)).mul (hX.comp measurable_snd)))
  · apply Measurable.tsum
    intro i
    exact ((A.meas i).comp measurable_fst).mul (measurable_const.mul
      (hJ.comp (measurable_const.mul (hX.comp measurable_snd))))

end Sampler
end Selberg
