module

public import SelbergOrthogonality.MixedMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! # The operator bound for the continuous part -/

noncomputable section
open Real Filter MeasureTheory Set
namespace Selberg

namespace Mode

variable (d : Mode)

theorem omega_measurable (Y : ℝ) : Measurable (d.omega Y) := by
  unfold omega
  exact (measurable_id.pow_const _).mul (Measurable.ite measurableSet_Ici
    (measurable_id.pow_const _) measurable_const)

theorem omega_integrable {Y : ℝ} (hY : exp 2 ≤ Y) :
    Integrable (fun u => d.seedBound Y u * d.omega Y (pt u)) mixed := by
  have hY₀ := (exp_pos _).trans_le hY
  apply mixed_integrable (f := fun u => d.seedBound Y u * d.omega Y (pt u)) ((d.seedBound_measurable Y).mul ((d.omega_measurable Y).comp pt_measurable))
  · apply Summable.of_norm_bounded_eventually_nat U_summable
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop Y,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (1:ℝ)] with n hn hn'
    have hn₀ := hY₀.trans_le hn
    rw [pt_nat]
    simp only [seedBound, Sum.elim_inl, omega, ite_eq_left hn]
    rw [norm_of_nonneg (mul_nonneg (mul_nonneg (d.u_nonneg _ _) (by positivity))
      (by positivity)), mul_assoc, ← rpow_add hn₀, ← rpow_add hn₀, div_eq_mul_inv,
      ← rpow_neg_one]
    apply mul_le_mul ((d.u_le_B Y n).trans (d.B_le_U hY n)) _ (by positivity) (U_nonneg _)
    apply rpow_le_rpow_of_exponent_le hn'
    unfold gain
    linarith [d.decay]
  · rw [← Ioo_union_Ici_eq_Ioi hY₀,integrableOn_union]
    constructor
    · have hb : -1 < -d.β + -d.β := by linarith [d.β_lt]
      have ht := (intervalIntegrable_iff_integrableOn_Ioc_of_le hY₀.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hb)
      apply (ht.mono_set Ioo_subset_Ioc_self).congr_fun _ measurableSet_Ioo
      intro x hx
      dsimp only [pt_real]
      simp only [seedBound,Sum.elim_inr,ite_eq_left hx.1,omega,
        ite_eq_right hx.2.not_ge, mul_one, rpow_add hx.1]
    · rw [integrableOn_Ici_iff_integrableOn_Ioi]
      have hb : -d.β + (-d.β + -d.gain) < -1 := by
        have h := d.decay
        unfold gain
        linarith [d.σ_lt_β]
      apply (integrableOn_Ioi_rpow_of_lt hb hY₀).congr_fun _ measurableSet_Ioi
      intro x hx
      have hx₀ := hY₀.trans hx
      dsimp only [pt_real]
      simp only [seedBound,Sum.elim_inr,ite_eq_left hx₀,omega,
        ite_eq_left (le_of_lt (show Y < x from hx)), rpow_add hx₀]

end Mode

namespace Sampler
variable {d : Mode} {Y : ℝ} (A : Sampler d Y)

def column (q : ℝ) (v u : Space) := d.seedBound Y u * |A.L q (pt u) v|

def ColumnBound (q : ℝ) (v : Space) : Prop :=
  Integrable (A.column q v) mixed ∧
  ∫ u, A.column q v u ∂mixed ≤ d.allowance Y v / 2

theorem column_nonneg (q : ℝ) (v u : Space) : 0 ≤ A.column q v u :=
  mul_nonneg (d.seedBound_nonneg _ _) (abs_nonneg _)

theorem column_measurable (q : ℝ) (v : Space) : Measurable (A.column q v) :=
  (d.seedBound_measurable _).mul
    (continuous_abs.measurable.comp ((A.L_measurable q).comp
      (measurable_id.prodMk (measurable_const (a := v)))))

theorem real_bound_of_le (hY : exp 2 ≤ Y) {C q : ℝ} (hq : 0 < q)
    (h : ∀ q x y : ℝ, 0 < q → 0 < x → 0 < y →
      |A.K q x y| ≤ C * q ^ d.τ * d.omega Y x * y ^ (-d.β))
    (hq' : (∫ u, d.seedBound Y u * d.omega Y (pt u) ∂mixed) * (C * q ^ d.τ) ≤ 1/2) :
    ∀ y : ℝ, A.ColumnBound q (.inr y) := by
  intro y
  let w (u : Space) := d.seedBound Y u * d.omega Y (pt u)
  have hw : Integrable w mixed := d.omega_integrable hY
  by_cases hy : 0 < y
  · have hm (u : Space) : A.column q (.inr y) u ≤ w u * (C*q^d.τ*y^(-d.β)) := by
      unfold column w
      rw [A.L_real _ _ hy, mul_assoc]
      by_cases hu : 0 < pt u
      · exact mul_le_mul_of_nonneg_left ((h _ _ _ hq hu hy).trans
          (le_of_eq (by ring))) (d.seedBound_nonneg _ _)
      · have hzero : d.seedBound Y u = 0 := by
          cases u with
          | inl n =>
            have : n = 0 := by simpa using hu
            subst n; exact d.seedBound_zero _
          | inr x => exact ite_eq_right hu
        rw [hzero,zero_mul,zero_mul]
    have hw' := hw.mul_const (C*q^d.τ*y^(-d.β))
    have hi : Integrable (A.column q (.inr y)) mixed :=
      hw'.mono' (A.column_measurable _ _).aestronglyMeasurable
        (Eventually.of_forall fun u => by rw [norm_of_nonneg (A.column_nonneg _ _ _)]; exact hm u)
    refine ⟨hi,(integral_mono hi hw' hm).trans ?_⟩
    rw [integral_mul_const, ← mul_assoc]
    simp only [Mode.allowance,Sum.elim_inr,ite_eq_left hy]
    exact (mul_le_mul_of_nonneg_right hq' (by positivity : 0 ≤ y^(-d.β))).trans
      (le_of_eq (by ring))
  · have hz : A.column q (.inr y) = 0 := by
      ext u
      simp [column,A.L_zero _ _ (not_lt.mp hy)]
    simp [ColumnBound,hz,Mode.allowance,hy]

theorem real_bound (hY : exp 2 ≤ Y) :
    ∃ q : ℝ, 0 < q ∧ ∀ y : ℝ, A.ColumnBound q (.inr y) := by
  let w (u : Space) := d.seedBound Y u * d.omega Y (pt u)
  obtain ⟨C,_,h⟩ := K_bound d
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop d.τ_pos).eventually_ge_atTop (2*C*(∫ u, w u ∂mixed)))).exists
  let q := t⁻¹
  have hq : 0 < q := inv_pos.mpr ht
  have hq' : (∫ u, w u ∂mixed) * (C * q ^ d.τ) ≤ 1/2 := by
    unfold q
    rw [inv_rpow ht.le, ← div_eq_mul_inv, ← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  exact ⟨q,hq,A.real_bound_of_le hY hq (h A) hq'⟩

end Sampler
end Selberg
