module

public import SelbergOrthogonality.Interpolation
public import SelbergOrthogonality.Bessel

@[expose] public section

/-! # Taylor estimate for the kernel in relative coordinates -/

noncomputable section
open Real Filter
namespace Selberg

theorem JDecay.approx {N : ℕ} {k r : ℝ} (hN : 0 < N) (hk : 0 < k) (hr : 0 ≤ r)
    (hd : JDecay (k+N) (r+N)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v w : ℝ, 0 < v → v < w →
      |J k w - polyApprox (J k) N v w| ≤ C * v ^ (-r) * ((w-v)/v)^N := by
  obtain ⟨C,hC,h⟩ := hd
  refine ⟨C,hC,fun v w hv hw => ?_⟩
  obtain ⟨u,⟨h₁,_⟩,he⟩ := approx_error hN (J_smooth hk) hw
  have hu := hv.trans h₁
  have hm := h u hu
  have hb : |J (k+N) u| ≤ C / v ^ (r+N) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_right
      (rpow_le_rpow hv.le h₁.le (by positivity)) (abs_nonneg _)) hm
  rw [he,abs_div,abs_mul,J_iterated hk,abs_pow,abs_of_pos (sub_pos.mpr hw),Nat.abs_cast]
  have ht : (1:ℝ) ≤ N.factorial := by exact_mod_cast Nat.factorial_pos N
  calc
    _ ≤ |J (k+N) u| * (w-v)^N := div_le_self (by positivity) ht
    _ ≤ C / v ^ (r+N) * (w-v)^N := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by rw [rpow_add hv, rpow_natCast, rpow_neg hv.le,div_pow]; ring

theorem relative_gap {α X P z S W : ℝ} (hX : 0 < X) (hP : X < P) (hP' : P ≤ 4*X)
    (hz : 0 < z) (ha : 0 < α) (ha' : α ≤ 1) (hs : P-X ≤ S * W) :
    (z * P^α - z * X^α) / (z * X^α) ≤ S * (W/X) := by
  have h := (power_increment hX ha ha' le_rfl hP hP').2
  rw [← mul_sub, mul_div_mul_left _ _ hz.ne',div_le_iff₀ (by positivity)]
  apply h.trans
  rw [show S * (W/X) * X^α = X^α/X * (S*W) by ring]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

end Selberg
