module

public import SelbergOrthogonality.Construction

@[expose] public section

/-! # Prescribing the scale in degree 101 -/

noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace Selberg

namespace Mode

theorem seedBound_anti (d : Mode) {X Y : ℝ} (h : X ≤ Y) (u : Space) :
    d.seedBound Y u ≤ d.seedBound X u := by
  cases u with
  | inr => exact le_rfl
  | inl n =>
    simp only [seedBound,Sum.elim_inl]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold Mode.u
    split
    · exact le_rfl
    apply extend_mono (d.b_nonneg _)
    intro p _
    by_cases hp : Y ≤ (p:ℝ)
    · simp [Mode.b,hp,h.trans hp]
    rw [show d.b Y p = 0 from ite_eq_right hp]
    exact d.b_nonneg _ _

theorem omega_le (d : Mode) {X Y x : ℝ} (hX : 1 ≤ X) (h : X ≤ Y) (hx : 0 < x) :
    d.omega Y x ≤ Y^d.gain * d.omega X x := by
  have hg := d.gain_pos
  have h1 := one_le_rpow (hX.trans h) hg.le
  by_cases hy : Y ≤ x
  · simp only [omega,ite_eq_left hy,ite_eq_left (h.trans hy)]
    exact le_mul_of_one_le_left (by positivity) h1
  by_cases hx' : X ≤ x
  · simp only [omega,ite_eq_right hy,ite_eq_left hx',mul_one]
    rw [mul_left_comm,rpow_neg hx.le d.gain,← div_eq_mul_inv]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div (by positivity)).mpr
      (rpow_le_rpow hx.le (le_of_not_ge hy) hg.le))
  simp only [omega,ite_eq_right hy,ite_eq_right hx',mul_one]
  exact le_mul_of_one_le_left (by positivity) h1

def costIntegral (d : Mode) (Y : ℝ) :=
  ∫ u, d.seedBound Y u * d.omega Y (pt u) ∂mixed

theorem costIntegral_le (d : Mode) {Y : ℝ} (hY : exp 2 ≤ Y) :
    d.costIntegral Y ≤ Y^d.gain * d.costIntegral (exp 2) := by
  have h0 := d.omega_integrable (Y := exp 2) le_rfl
  unfold costIntegral
  rw [← integral_const_mul]
  apply integral_mono (d.omega_integrable hY) (h0.const_mul _)
  intro u
  by_cases hu : 0 < pt u
  · dsimp only
    rw [mul_left_comm (Y^d.gain)]
    exact mul_le_mul (d.seedBound_anti hY u)
      (d.omega_le (one_le_exp (by norm_num)) hY hu) (d.omega_pos _ hu).le
      (d.seedBound_nonneg _ _)
  cases u with
  | inr x => simp [seedBound,show ¬0 < x from hu]
  | inl n =>
    have hn : n = 0 := by simpa using hu
    simp [hn,seedBound_zero]

end Mode

namespace LargeScale

def Y (L : ℝ) := L ^ Mode.large.k
def q (L : ℝ) := π / L^2

theorem Y_top : Tendsto Y atTop atTop := tendsto_rpow_atTop Mode.large.k_pos

theorem q_pos {L : ℝ} (hL : 0 < L) : 0 < q L := by unfold q; positivity

theorem cost_eq {L : ℝ} (hL : 0 < L) (C : ℝ) :
    (Y L ^ Mode.large.gain * Mode.large.costIntegral (exp 2)) * (C * q L ^ Mode.large.τ) =
      Mode.large.costIntegral (exp 2) * C * π ^ Mode.large.τ * L ^ (-(271/8:ℝ)) := by
  have he : Mode.large.k * Mode.large.gain - 2*Mode.large.τ = -(271/8:ℝ) := by
    norm_num [Mode.k,Mode.gain,Mode.δ,Mode.order,Mode.τ,Mode.ρ,Mode.β]
  rw [Y,q,div_rpow pi_pos.le (by positivity),← rpow_mul hL.le,
    ← rpow_natCast_mul hL.le,Nat.cast_ofNat,← he,rpow_sub hL]
  ring

theorem cost_small (C : ℝ) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop,
      Mode.large.costIntegral (Y L) * (C * q L ^ Mode.large.τ) ≤ 1/2 := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<271/8)).const_mul
    (Mode.large.costIntegral (exp 2) * C * π ^ Mode.large.τ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    Y_top.eventually_ge_atTop (exp 2),eventually_gt_atTop 0] with L h hY hL
  have := q_pos hL
  apply (mul_le_mul_of_nonneg_right (Mode.large.costIntegral_le hY) (by positivity)).trans
  rw [cost_eq hL]
  exact h.le

theorem columns (h : PrimeError) :
    ∀ᶠ L : ℝ in atTop, ∀ A : Sampler .large (Y L), ∀ v, A.ColumnBound (q L) v := by
  obtain ⟨C,hC,hk⟩ := Sampler.K_bound .large
  filter_upwards [cost_small C hC,Y_top.eventually (h.nat_bound .large),
    Y_top.eventually_ge_atTop (exp 2),eventually_gt_atTop 0] with L hc hn hY hL A v
  cases v with
  | inl p => exact hn A _ p
  | inr y => exact A.real_bound_of_le hY (q_pos hL) (hk A) hc y

end LargeScale
end Selberg
