module

public import SelbergOrthogonality.EulerProduct
public import SelbergOrthogonality.GammaRatio

@[expose] public section

/-! # Extending the functional equation across the poles of the gamma factors -/

noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate
namespace Selberg

def reflect (f : ℂ → ℂ) (s : ℂ) := conj (f (1 - conj s))

theorem reflect_differentiable {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    Differentiable ℂ (reflect f) := by
  let F := fun z : ℂ => f (1-z)
  have hF : Differentiable ℂ F := h.comp ((differentiable_const _).sub differentiable_id)
  have he : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa using Complex.continuous_conj.continuousWithinAt.tendsto_nhdsWithin
      (x := (0:ℂ)) (s := {(0:ℂ)}ᶜ) (t := {(0:ℂ)}ᶜ) (by intro z hz; simpa using hz)
  intro z
  have hd := ((hF (conj z)).hasDerivAt.tendsto_slope_zero.comp he)
  have hc := Complex.continuous_conj.continuousAt.tendsto.comp hd
  apply HasDerivAt.differentiableAt (f' := conj (deriv F (conj z)))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def,smul_eq_mul,map_mul,map_inv₀,map_sub,map_add,
    starRingEnd_self_apply,reflect,F] using hc

def value (m : ℕ) (g : ℂ → ℂ) (s : ℂ) := g s / (s-1)^m

namespace Archimedean
variable (A : Archimedean)

def reciprocal (s : ℂ) :=
  (A.Q:ℂ)^(-s) * ∏ j, (Complex.Gamma (A.weight j * s + A.shift j))⁻¹

def denominator (m : ℕ) (s : ℂ) := (s-1)^m * A.reciprocal s

theorem reciprocal_differentiable : Differentiable ℂ A.reciprocal := by
  apply Differentiable.mul
  · exact differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr A.hQ.ne'))
  · apply Differentiable.fun_finsetProd
    intro j _
    exact Complex.differentiable_one_div_Gamma.comp (f := fun s : ℂ => A.weight j * s + A.shift j)
      (by fun_prop)

theorem denominator_differentiable (m : ℕ) : Differentiable ℂ (A.denominator m) :=
  ((differentiable_id.sub (differentiable_const _)).pow _).mul A.reciprocal_differentiable

theorem reciprocal_eq (s : ℂ) : A.reciprocal s = (A.factor s)⁻¹ := by
  rw [reciprocal,factor,Complex.cpow_neg, mul_inv, Finset.prod_inv_distrib]

theorem factor_ne {s : ℂ} (hs : 0 < s.re) : A.factor s ≠ 0 := by
  apply mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr A.hQ.ne')))
  apply prod_ne_zero_iff.mpr
  intro j _
  apply Complex.Gamma_ne_zero_of_re_pos
  rw [Complex.add_re,Complex.re_ofReal_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos (A.hw j) hs) (A.hs j)

theorem denom_ne {s : ℂ} (hs : 0 < s.re) (h : s ≠ 1) (m : ℕ) : A.denominator m s ≠ 0 := by
  rw [denominator,reciprocal_eq]
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h)) (inv_ne_zero (A.factor_ne hs))

theorem recover {s : ℂ} (hs : 0 < s.re) (h : s ≠ 1) (m : ℕ) (g : ℂ → ℂ) :
    g s = A.factor s * value m g s * A.denominator m s := by
  rw [denominator,value,reciprocal_eq]
  have h₁ := A.factor_ne hs
  have h₂ := sub_ne_zero.mpr h
  field_simp

end Archimedean

namespace Continuation
variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ} (h : Continuation a A m g)

include h in
theorem global_equation (s : ℂ) :
    g s * reflect (A.denominator m) s = A.root * reflect g s * A.denominator m s := by
  suffices (fun z => g z * reflect (A.denominator m) z) =
      (fun z => A.root * reflect g z * A.denominator m z) from congrFun this s
  have hd := A.denominator_differentiable m
  apply entire_identity (h.entire.mul (reflect_differentiable hd))
    (((differentiable_const _).mul (reflect_differentiable h.entire)).mul hd) (z := 1/2)
  filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_re).mem_nhds
    (show (1/2:ℂ) ∈ {z | 0 < z.re} by norm_num),
    (isOpen_lt Complex.continuous_re (continuous_const (y := (1:ℝ)))).mem_nhds
      (show (1/2:ℂ) ∈ {z | z.re < 1} by norm_num)] with z hz hz'
  change 0 < z.re at hz
  change z.re < 1 at hz'
  have hw : 0 < (1-conj z).re := by simp; linarith
  have hne : z ≠ 1 := by intro h'; simp [h'] at hz'
  have hw' : 1-conj z ≠ 1 := by simp; intro he; simp [he] at hz
  have he : A.factor z * value m g z = A.root * conj (A.factor (1-conj z) *
      value m g (1-conj z)) := h.equation z hz hz'
  change g z * conj (A.denominator m (1-conj z)) = A.root * conj (g (1-conj z)) * A.denominator m z
  rw [A.recover hz hne m g,A.recover hw hw' m g,he,map_mul _ (_ * _) (A.denominator _ _)]
  ring

include h in
theorem left_equation {s : ℂ} (hs : s.re < 0) :
    value m g s = A.root * conj (A.factor (1-conj s) * value m g (1-conj s)) *
      A.reciprocal s := by
  have hw : 0 < (1-conj s).re := by simp; linarith
  have hw' : 1-conj s ≠ 1 := by simp; intro he; simp [he] at hs
  have he := h.global_equation s
  unfold reflect at he
  rw [A.recover hw hw' m g,map_mul _ (_ * _) (A.denominator _ _)] at he
  have hd : conj (A.denominator m (1-conj s)) ≠ 0 :=
    (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (A.denom_ne hw hw' m)
  have hz : s ≠ 1 := by intro h'; norm_num [h'] at hs
  rw [value,div_eq_iff (pow_ne_zero m (sub_ne_zero.mpr hz))]
  apply mul_right_cancel₀ hd
  refine he.trans ?_
  unfold Archimedean.denominator
  ring

end Continuation
def line (x t : ℝ) : ℂ := x + (t:ℂ)*Complex.I

@[simp] theorem line_re (x t : ℝ) : (line x t).re = x := by simp [line]
@[simp] theorem line_im (x t : ℝ) : (line x t).im = t := by simp [line]

theorem line_reflect (x t : ℝ) : 1 - conj (line (-x) t) = line (1+x) t := by
  apply Complex.ext <;> simp [sub_eq_add_neg]

namespace Archimedean
variable (A : Archimedean)

def base (B : ℝ) (j : Fin A.r) : ℂ := A.shift j - A.weight j * B

def span (B : ℝ) (j : Fin A.r) : ℝ := A.weight j * (1+2*B)

def quotient (B t : ℝ) : ℂ :=
  ∏ j, gammaRatio (A.base B j) (A.weight j) (A.span B j) t

theorem quotient_eq (B t : ℝ) :
    A.quotient B t =
      (∏ j, Complex.Gamma (A.weight j * line (1+B) t + A.shift j)) *
      ∏ j, (Complex.Gamma (A.weight j * line (-B) t + A.shift j))⁻¹ := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have h₁ : vertical (A.base B j + A.span B j) (A.weight j) t =
      A.weight j * line (1+B) t + A.shift j := by
    unfold vertical base span line
    push_cast
    ring
  have h₂ : vertical (A.base B j) (A.weight j) t = A.weight j * line (-B) t + A.shift j := by
    unfold vertical base line
    push_cast
    ring
  rw [gammaRatio,h₁,h₂]

theorem quotient_norm (B t : ℝ) :
    ‖A.factor (line (1+B) t)‖ * ‖A.reciprocal (line (-B) t)‖ =
      A.Q^(1+2*B) * ‖A.quotient B t‖ := by
  rw [quotient_eq, factor,reciprocal,norm_mul,norm_mul,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos A.hQ,Complex.norm_cpow_eq_rpow_re_of_pos A.hQ,
    Complex.neg_re,line_re,line_re,neg_neg,mul_mul_mul_comm,← Real.rpow_add A.hQ]
  rw [show 1+B+B = 1+2*B by ring]

end Archimedean

theorem Continuation.line_norm {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) {B : ℝ} (hB : 0 < B) (t : ℝ) :
    ‖value m g (line (-B) t)‖ =
      A.Q^(1+2*B) * ‖A.quotient B t‖ * ‖value m g (line (1+B) t)‖ := by
  rw [h.left_equation (by simp [hB]),line_reflect,norm_mul,norm_mul,A.hr,one_mul,
    Complex.norm_conj,norm_mul, mul_right_comm,A.quotient_norm]

end Selberg
