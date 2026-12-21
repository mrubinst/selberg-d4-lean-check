module

public import SelbergOrthogonality.DegreeGrowth

@[expose] public section

/-! # The degree is determined by the Dirichlet coefficients and is additive -/

noncomputable section
open Filter
namespace Selberg

theorem value_mul (m n : ℕ) (f g : ℂ → ℂ) (z : ℂ) :
    value (m+n) (fun s => f s*g s) z = value m f z * value n g z := by
  rw [value,value,value,pow_add,div_mul_div_comm]

def HasDegree (a : Coeff) (d : ℝ) : Prop :=
  ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧
    (∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (value m g s)) ∧ DegreeGrowth (value m g) d

open Classical in
def degree (a : Coeff) := if h : ∃ d, HasDegree a d then h.choose else (0:ℝ)

namespace HasDegree
variable {a b : Coeff} {d e : ℝ}

theorem unique (hd : HasDegree a d) (he : HasDegree a e) : d = e := by
  obtain ⟨m,f,hf,hs,hf'⟩ := hd
  obtain ⟨n,g,hg,ht,hg'⟩ := he
  have hh : (fun z : ℂ => f z * (z-1)^n) = fun z : ℂ => g z * (z-1)^m := by
    apply entire_identity (by fun_prop) (by fun_prop) (z := 2)
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {z | 1 < z.re} by norm_num)] with s h
    have hn : s-1 ≠ 0 := sub_ne_zero.mpr (by
      change 1 < s.re at h
      intro h'; simp [h'] at h)
    exact (div_eq_div_iff (pow_ne_zero m hn) (pow_ne_zero n hn)).mp
      ((hs s h).LSeries_eq.symm.trans (ht s h).LSeries_eq)
  apply hf'.unique hg'
  filter_upwards [eventually_gt_atTop 0] with B hB t
  have hz : line (-B) t - 1 ≠ 0 := sub_ne_zero.mpr fun he => by
    have := congrArg Complex.re he
    simp at this
    linarith
  exact (div_eq_div_iff (pow_ne_zero m hz) (pow_ne_zero n hz)).mpr (congrFun hh _)

theorem mul (hd : HasDegree a d) (he : HasDegree b e) : HasDegree (a*b) (d+e) := by
  obtain ⟨m,f,hf,hs,hf'⟩ := hd
  obtain ⟨n,g,hg,ht,hg'⟩ := he
  refine ⟨m+n,fun z => f z * g z,hf.mul hg,?_,?_⟩
  · intro s h
    rw [value_mul]
    exact ArithmeticFunction.LSeriesHasSum_mul (hs s h) (ht s h)
  · rw [show value (m+n) (fun z => f z*g z) = fun z => value m f z * value n g z from
      funext (value_mul m n f g)]
    exact hf'.mul hg'

theorem eq (hd : HasDegree a d) : degree a = d := by
  unfold degree
  rw [dite_eq_left (show ∃ e, HasDegree a e from ⟨_,hd⟩)]
  exact HasDegree.unique (Exists.choose_spec _) hd

end HasDegree

theorem Continuation.hasDegree {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) : HasDegree a A.degree :=
  ⟨m,g,h.entire,h.series,h.growth ha⟩

theorem Member.hasDegree {a : Coeff} (ha : Member a) : HasDegree a (degree a) := by
  obtain ⟨_,_,_,h⟩ := ha.analytic
  have hh := h.hasDegree ha.mult.map_one
  rw [hh.eq]
  exact hh

theorem degree_add (a b : Coeff) (ha : Member a) (hb : Member b) :
    degree (a*b) = degree a + degree b :=
  (ha.hasDegree.mul hb.hasDegree).eq

end Selberg
