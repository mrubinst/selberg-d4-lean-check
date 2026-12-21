module

public import SelbergOrthogonality.Growth
public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Finite order from the theta transformation -/

noncomputable section
open Filter Real MeasureTheory Set
open scoped Topology
namespace Selberg

/-- This weaker form of the exponential maximum estimate is uniform in
the exponent. It avoids any vertical asymptotics for Γ. -/
theorem rpow_exp_bound {u a b : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 < b) :
    u ^ a * exp (-b * u) ≤ exp (a ^ 2 / b) := by
  rw [rpow_def_of_pos hu, ← exp_add, exp_le_exp, le_div_iff₀ hb]
  have hlog := log_le_sub_one_of_pos (sqrt_pos_of_pos hu)
  rw [log_sqrt hu.le] at hlog
  have h := mul_le_mul_of_nonneg_right (show log u ≤ 2 * √u by linarith)
    (mul_nonneg ha hb.le)
  nlinarith [sq_nonneg (a - b * √u),
    congrArg (fun x : ℝ => b^2 * x) (sq_sqrt hu.le)]

def ThetaSymmetry (f : ℝ → ℂ) (k : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → f (1/t) = (↑(t ^ k) : ℂ) * f t

def ExpDecay (f : ℝ → ℂ) : Prop :=
  ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * exp (-b * t)

theorem ExpDecay.rapid {f : ℝ → ℂ} (h : ExpDecay f) (r : ℝ) :
    f =O[atTop] fun x => x ^ r := by
  obtain ⟨b, C, hb, _, hC⟩ := h
  refine Asymptotics.IsBigO.trans (g := fun t : ℝ => exp (-b*t))
    (Asymptotics.IsBigO.of_bound C ?_) (isLittleO_exp_neg_mul_rpow_atTop hb r).isBigO
  filter_upwards [eventually_ge_atTop 1] with x hx
  simpa only [norm_of_nonneg (exp_pos _).le] using hC x hx

private def kernelMajorant (t : ℝ) := if t ≤ 1 then (1 : ℝ) else t ^ (-2 : ℝ)

private theorem kernelMajorant_int : IntegrableOn kernelMajorant (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  refine ⟨(integrableOn_const (C := (1:ℝ)) (by simp [Real.volume_Ioc])).congr_fun ?_ measurableSet_Ioc,
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zero_lt_one).congr_fun
      ?_ measurableSet_Ioi⟩
  · exact fun t ht => by simp [kernelMajorant, ht.2]
  · exact fun t ht => by simp [kernelMajorant, not_le.mpr (mem_Ioi.mp ht)]

private theorem integrand_bound {f : ℝ → ℂ} {k b C : ℝ}
    (hk : 0 < k) (h : ThetaSymmetry f k) (hb : 0 < b) (hc : 0 ≤ C)
    (hC : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * exp (-b * t))
    (z : ℂ) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (z-1) • f t‖ ≤
      (C * exp ((k+1+‖z‖)^2 / b)) * kernelMajorant t := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have h₀ := norm_nonneg z
  have hl := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hr := Complex.re_le_norm z
  by_cases hle : t ≤ 1
  · let u := 1/t
    have hu : 0 < u := one_div_pos.mpr ht
    have hu1 : 1 ≤ u := (one_le_div ht).mpr hle
    have he := h u hu
    rw [show 1/u = t by simp [u]] at he
    have hrp : t ^ (z.re - 1) = u ^ (1 - z.re) := by
      rw [show t = u⁻¹ by simp [u], inv_rpow hu.le, ← rpow_neg hu.le, neg_sub]
    rw [kernelMajorant, ite_eq_left hle, mul_one, he, norm_mul,
      Complex.norm_real, norm_of_nonneg (rpow_pos_of_pos hu k).le, hrp, ← mul_assoc,
      ← rpow_add hu]
    calc
      _ ≤ u ^ (k + 1 + ‖z‖) * (C * exp (-b * u)) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le hu1 (by linarith)) (hC u hu1)
          (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (rpow_exp_bound hu (by positivity) hb) hc
  · have h1 := (not_le.mp hle).le
    rw [kernelMajorant, ite_eq_right hle]
    calc
      _ ≤ t ^ (k + 1 + ‖z‖ + (-2 : ℝ)) * (C * exp (-b * t)) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le h1 (by linarith)) (hC t h1)
          (norm_nonneg _) (by positivity)
      _ = (C * (t ^ (k + 1 + ‖z‖) * exp (-b * t))) * t ^ (-2 : ℝ) := by
        rw [rpow_add ht]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (rpow_exp_bound ht (by positivity) hb) hc) (by positivity)

theorem mellin_growth {f : ℝ → ℂ} {k : ℝ}
    (hk : 0 < k) (h : ThetaSymmetry f k) (hd : ExpDecay f) :
    QuadraticGrowth (mellin f) := by
  obtain ⟨b, C, hb, hc, hC⟩ := hd
  let D := C * ∫ t in Ioi (0 : ℝ), kernelMajorant t
  refine ⟨1 + |D| + (k+1)^2 / b, by positivity, fun z => ?_⟩
  let E := (k + 1 + ‖z‖)^2 / b
  have hz := norm_nonneg z
  have h₁ : D ≤ exp ((1 + |D|) * (1 + ‖z‖)^2) := by
    refine le_trans (le_abs_self _) (le_trans ?_ (add_one_le_exp _))
    have hle := le_mul_of_one_le_right (show 0 ≤ 1+|D| by positivity)
      (show (1:ℝ) ≤ (1+‖z‖)^2 by nlinarith)
    linarith
  have h₂ : E ≤ (k+1)^2 / b * (1 + ‖z‖)^2 := by
    unfold E
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
    nlinarith
  calc
    ‖mellin f z‖ ≤ ∫ t in Ioi (0:ℝ), (C * exp E) * kernelMajorant t := by
      exact norm_integral_le_of_norm_le (kernelMajorant_int.integrable.const_mul _)
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
          integrand_bound hk h hb hc hC z t ht)
    _ = D * exp E := by
      rw [integral_const_mul]
      unfold D
      ring
    _ ≤ _ := by
      rw [add_mul, exp_add]
      exact mul_le_mul h₁ (exp_le_exp.mpr h₂) (exp_pos _).le (exp_pos _).le

end Selberg
