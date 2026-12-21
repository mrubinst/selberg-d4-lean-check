module

public import SelbergOrthogonality.LocalFactors
public import SelbergOrthogonality.PrimePairing
public import SelbergOrthogonality.Degree
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.NumberTheory.LSeries.Injectivity

@[expose] public section

/-! # The degree gap and primitive factorization in the Selberg class -/

noncomputable section
open Real Filter
open scoped Topology ComplexConjugate
namespace Selberg

namespace Continuation
variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g)
include h

theorem zero_degree_norm (he : Everywhere a) (hd : A.degree = 0) (s : ℂ) :
    ‖LSeries a s‖ = A.Q^(1-2*s.re) * ‖LSeries a (1-conj s)‖ := by
  let _ := Archimedean.no_gamma hd
  have hp : Differentiable ℂ (fun z : ℂ => (A.Q:ℂ)^z) :=
    differentiable_id.const_cpow (.inl (Complex.ofReal_ne_zero.mpr A.hQ.ne'))
  have hm : Differentiable ℂ (fun z : ℂ => (A.Q:ℂ)^(-z)) :=
    differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr A.hQ.ne'))
  have hh : LSeries a = fun z => A.root *
      reflect (fun w => (A.Q:ℂ)^w * LSeries a w) z * (A.Q:ℂ)^(-z) := by
    apply entire_identity he.entire
      (((differentiable_const _).mul (reflect_differentiable (hp.mul he.entire))).mul hm)
      (z := -1)
    filter_upwards [(isOpen_lt Complex.continuous_re (continuous_const (y := (0:ℝ)))).mem_nhds
      (show (-1:ℂ) ∈ {z | z.re < 0} by norm_num)] with z hz
    change z.re < 0 at hz
    have h₁ : z ≠ 1 := by intro hn; norm_num [hn] at hz
    have h₂ : 1-conj z ≠ 1 := by simp; intro hn; simp [hn] at hz
    have hf := h.left_equation hz
    rw [h.eq_series he h₁,h.eq_series he h₂,Archimedean.factor,Archimedean.reciprocal,
      Finset.prod_of_isEmpty,Finset.prod_of_isEmpty,mul_one,mul_one] at hf
    exact hf
  rw [congrFun hh s,reflect,norm_mul,norm_mul,A.hr,one_mul,Complex.norm_conj,norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos A.hQ,Complex.norm_cpow_eq_rpow_re_of_pos A.hQ,
    Complex.neg_re,Complex.sub_re,Complex.one_re,Complex.conj_re,mul_right_comm,
    ← rpow_add A.hQ,show 1 - s.re + -s.re = 1 - 2*s.re by ring]

theorem zero_degree_lower (ha : Member a) (hd : A.degree = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, c ≤ ‖LSeries a s‖ := by
  have he : Everywhere a := h.everywhere ha.mult.map_one (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (A.Q^2)
  have hn (n : ℕ) (hf : N < n) : a n = 0 :=
    h.finite_support ha.mult.map_one hd n (hN.trans (by exact_mod_cast hf))
  obtain ⟨c,hc,hc'⟩ := polynomial_lower hn ha.mult ha.euler he
  refine ⟨c,hc,fun s => ?_⟩
  rcases le_total (1/2) s.re with hs|hs
  · exact hc' _ hs
  rw [h.zero_degree_norm he hd]
  exact (hc' (1-conj s) (by simp; linarith)).trans (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_rpow (h.one_le_Q ha.mult.map_one hd) (by linarith)))

theorem unit_of_zero_degree (ha : Member a) (hd : A.degree = 0) : a = 1 := by
  have he : Everywhere a := h.everywhere ha.mult.map_one (by linarith)
  obtain ⟨c,hc,hb⟩ := h.zero_degree_lower ha hd
  have hn (z : ℂ) : LSeries a z ≠ 0 := norm_pos_iff.mp (hc.trans_le (hb z))
  have hi := he.entire.inv hn
  have hu (z : ℂ) : ‖(LSeries a)⁻¹ z‖ ≤ c⁻¹ := by
    rw [Pi.inv_apply,norm_inv]
    exact inv_anti₀ hc (hb z)
  have hbd : Bornology.IsBounded (Set.range (LSeries a)⁻¹) := by
    rw [Metric.isBounded_range_iff]
    refine ⟨c⁻¹+c⁻¹,fun x y => ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hu x) (hu y))
  have heq (z w : ℂ) : LSeries a z = LSeries a w :=
    inv_injective (hi.apply_eq_apply_of_bounded hbd z w)
  have ht : LSeries.abscissaOfAbsConv a < ⊤ :=
    (he 2).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have hcst : LSeries a = LSeries (1:Coeff) := by
    funext z
    rw [(unit_series z).LSeries_eq,← ha.mult.map_one]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (Eventually.of_forall fun x : ℝ => heq z x)) (LSeries.tendsto_atTop ht)
  have ht₁ : LSeries.abscissaOfAbsConv (1:Coeff) < ⊤ :=
    (show LSeriesSummable (1:Coeff) 2 from HasSum.summable (unit_series 2)).abscissaOfAbsConv_le.trans_lt
      (EReal.coe_lt_top _)
  exact DFunLike.ext' (LSeries_injOn (show (fun n => a n) ∈ _ from ⟨by simp,ht⟩)
    (show (fun n => (1:Coeff) n) ∈ _ from ⟨by simp,ht₁⟩) hcst)

end Continuation

theorem degree_gap (a : Coeff) (ha : Member a) (hn : a ≠ 1) : 1 ≤ degree a := by
  obtain ⟨A,m,g,h⟩ := ha.analytic
  rw [(h.hasDegree ha.mult.map_one).eq]
  by_contra! hd
  exact hn (h.unit_of_zero_degree ha (h.degree_zero ha.mult.map_one hd))

theorem Member.factors {a : Coeff} (ha : Member a) : Factors a :=
  factors_of_degree degree degree_gap degree_add a ha

end Selberg
