module

public import SelbergOrthogonality.Rapid
public import Mathlib.NumberTheory.LSeries.Deriv

@[expose] public section

/-! # The open interval (0,1) contains no degree -/

noncomputable section
open Real Filter Finset
open scoped Topology
namespace Selberg

def Everywhere (a : Coeff) := ∀ s : ℂ, LSeriesSummable a s

namespace Everywhere
variable {a : Coeff} (he : Everywhere a)
include he

theorem entire : Differentiable ℂ (LSeries a) := by
  intro z
  apply HasDerivAt.differentiableAt
  apply LSeries_hasDerivAt
  exact (he (z-1)).abscissaOfAbsConv_le.trans_lt
    (EReal.coe_lt_coe_iff.mpr (by simp))

theorem bounded (x : ℝ) : Upper (fun t => LSeries a (line x t)) 0 := by
  let w := fun n : ℕ => ‖a n‖ / (n:ℝ)^x
  have hs : Summable w := by
    have ht : Summable (LSeries.term a (x:ℂ)) := he _
    simpa only [norm_term,Complex.ofReal_re] using ht.norm
  have hm : 0 ≤ ∑' n, w n := tsum_nonneg (fun _ => by unfold w; positivity)
  refine ⟨1+∑' n, w n,by positivity,fun t => ?_⟩
  rw [rpow_zero,mul_one]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact tsum_of_norm_bounded hs.hasSum fun n => by rw [norm_term,line_re]

end Everywhere

namespace Continuation
variable {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g)
include h

theorem eq_series (he : Everywhere a) {s : ℂ} (hs : s ≠ 1) :
    value m g s = LSeries a s := by
  have heq : g = (fun z : ℂ => LSeries a z * (z-1)^m) := by
    apply entire_identity h.entire (he.entire.mul (by fun_prop)) (z := 2)
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z | 1 < z.re} by norm_num)] with z hz
    have hz' : z ≠ 1 := by change 1 < z.re at hz; intro hn; simp [hn] at hz
    exact (div_eq_iff (pow_ne_zero _ (sub_ne_zero.mpr hz'))).mp (h.series z hz).LSeries_eq.symm
  rw [value,heq,mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hs))]

theorem degree_zero (ha : a 1 = 1) (hd : A.degree < 1) : A.degree = 0 := by
  apply le_antisymm _ A.degree_nonneg
  by_contra! hp
  have he : Everywhere a := h.everywhere ha hd
  obtain ⟨E,hE⟩ := h.growth ha
  obtain ⟨B,hB,h₀,h₁⟩ := (hE.and ((eventually_gt_atTop 0).and
    ((tendsto_atTop_add_const_right atTop (1/2) tendsto_id).const_mul_atTop hp
      |>.eventually (eventually_gt_atTop E)))).exists
  have heq : (fun t => value m g (line (-B) t)) = fun t => LSeries a (line (-B) t) := by
    funext t
    apply h.eq_series he
    intro hh
    have := congrArg Complex.re hh
    simp at this
    linarith
  have hl := hB.2
  rw [heq] at hl
  exact (sub_pos.mpr h₁).not_ge (hl.le_upper (he.bounded (-B)))

end Continuation

theorem Archimedean.no_gamma {A : Archimedean} (hd : A.degree = 0) : IsEmpty (Fin A.r) := by
  refine ⟨fun j => ?_⟩
  have hp : 0 < A.degree := mul_pos (by norm_num)
    (sum_pos (fun i _ => A.hw i) ⟨j,mem_univ _⟩)
  exact hp.ne' hd

theorem Continuation.finite_support {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) (ha : a 1 = 1) (hd : A.degree = 0)
    (n : ℕ) (hn : A.Q^2 < (n:ℝ)) : a n = 0 := by
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
  have hn₀ : 0 < n := Nat.cast_pos.mp hn'
  have hr : A.Q^2 / (n:ℝ) < 1 := (div_lt_one hn').mpr hn
  have hv := tendsto_rpow_atTop_of_base_lt_one _ (show -1 < A.Q^2 / (n:ℝ) from
    neg_one_lt_zero.trans_le (by positivity)) hr
  let M := ∫ t, moment m 0 t
  have ht := hv.const_mul (A.Q * 2 * M)
  rw [mul_zero] at ht
  have he : ‖a n‖ * ‖mainMass m‖ ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [h.right_bound ha,eventually_gt_atTop 0] with B hB hb
    let C := A.Q^(1+2*B)*2
    have hC : 0 < C := mul_pos (rpow_pos_of_pos A.hQ _) (by norm_num)
    have hf (t : ℝ) : ‖value m g (line (-B) t)‖ ≤ C * (1+|t|)^(0:ℝ) := by
      let _ := Archimedean.no_gamma hd
      rw [h.line_norm hb,Archimedean.quotient,Finset.prod_of_isEmpty,norm_one,
        mul_one,rpow_zero,mul_one]
      exact mul_le_mul_of_nonneg_left (hB t).2 (rpow_pos_of_pos A.hQ _).le
    have h₁ : Tendsto (fun U : ℝ => exp (-(U/(4*n)))) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_div_const (by positivity : 0 < 4*(n:ℝ))))
    have h₂ := (h₁.const_mul (offConstant a m * (n:ℝ)^2)).const_add (C * M * (n:ℝ)^(-B))
    rw [mul_zero,add_zero] at h₂
    have hm : A.Q * 2 * M * (A.Q^2 / (n:ℝ))^B = C * M * (n:ℝ)^(-B) := by
      unfold C
      rw [div_rpow (sq_nonneg _) hn'.le, rpow_neg hn'.le,rpow_add A.hQ,rpow_one,
        rpow_mul A.hQ.le,rpow_two,div_eq_mul_inv]
      ring
    rw [hm]
    apply ge_of_tendsto h₂
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (1+B)] with U hU hu
    simpa only [rpow_zero,mul_one] using
      h.coefficient_bound hC hb hU hu (le_refl (0:ℝ)) hf hn₀
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_left he
    (norm_pos_iff.mpr (mainMass_ne m))) (norm_nonneg _))

theorem Continuation.one_le_Q {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) (ha : a 1 = 1) (hd : A.degree = 0) : 1 ≤ A.Q := by
  by_contra! hQ
  have hz := h.finite_support ha hd 1 (by push_cast; nlinarith [A.hQ])
  exact one_ne_zero (ha.symm.trans hz)

end Selberg
