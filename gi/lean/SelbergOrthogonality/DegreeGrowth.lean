module

public import SelbergOrthogonality.Reflection
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Two-sided growth far to the left and the intrinsic degree -/

noncomputable section
open Real Filter Finset
open scoped Topology
namespace Selberg

theorem norm_term (a : Coeff) (s : ℂ) (n : ℕ) :
    ‖LSeries.term a s n‖ = ‖a n‖ / (n:ℝ)^s.re := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0 <;> simp [hn]

theorem term_difference (a : Coeff) (s : ℂ) :
    LSeries.term (a-1:Coeff) s = LSeries.term a s - LSeries.term (1:Coeff) s := by
  exact LSeries.term_sub a (1:Coeff) s

theorem right_tail {a : Coeff} (ha : a 1 = 0)
    (hs : Summable (LSeries.term a 2)) :
    Tendsto (fun x : ℝ => ∑' n : ℕ, ‖a n‖ / (n:ℝ)^x) atTop (𝓝 0) := by
  have hd : Summable (fun n : ℕ => ‖a n‖ / (n:ℝ)^(2:ℝ)) := by
    simpa only [norm_term,Complex.re_ofNat] using hs.norm
  have ht (n : ℕ) : Tendsto (fun x : ℝ => ‖a n‖ / (n:ℝ)^x) atTop (𝓝 0) := by
    by_cases hn : 1 < n
    · exact tendsto_const_nhds.div_atTop
        (tendsto_rpow_atTop_of_base_gt_one _ (by exact_mod_cast hn))
    rcases show n = 0 ∨ n = 1 by omega with rfl|rfl <;> simp [ha]
  have hb : ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, ‖‖a n‖ / (n:ℝ)^x‖ ≤ ‖a n‖ / (n:ℝ)^(2:ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with x hx n
    rw [norm_of_nonneg (by positivity)]
    by_cases hn : n = 0
    · simp [hn]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)) hx)
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℝ)) hd ht hb

theorem Continuation.right_bound {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) (ha : a 1 = 1) :
    ∀ᶠ B : ℝ in atTop, ∀ t : ℝ, 1/2 ≤ ‖value m g (line (1+B) t)‖ ∧
      ‖value m g (line (1+B) t)‖ ≤ 2 := by
  have hs (s : ℂ) (hs : 1 < s.re) :
      HasSum (LSeries.term (a-1:Coeff) s) (value m g s - 1) := by
    rw [term_difference]
    exact HasSum.sub (h.series s hs) (unit_series s)
  have ht := right_tail (a := a-1) (by change a 1 - (1:Coeff) 1 = 0; simp [ha]) (hs 2 (by norm_num)).summable
  filter_upwards [eventually_ge_atTop 1,
    (ht.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with B hB h' t
  let s := line (1+B) t
  have h₁ := hs s (by simp [s]; linarith)
  have he : ‖value m g s - 1‖ < 1/2 := by
    rw [← h₁.tsum_eq]
    apply lt_of_le_of_lt (norm_tsum_le_tsum_norm h₁.summable.norm)
    simp only [norm_term,s,line_re]
    exact h'
  have h₂ := (abs_norm_sub_norm_le (value m g s) 1).trans_lt he
  rw [norm_one,abs_lt] at h₂
  change 1/2 ≤ ‖value m g s‖ ∧ ‖value m g s‖ ≤ 2
  constructor <;> linarith

namespace Archimedean
variable (A : Archimedean)

theorem degree_nonneg : 0 ≤ A.degree :=
  mul_nonneg (by norm_num) (sum_nonneg fun i _ => (A.hw i).le)

theorem sum_span (B : ℝ) : ∑ j, A.span B j = A.degree * (B+1/2) := by
  simp only [span,← sum_mul,degree]
  ring

theorem quotient_bounds :
    ∀ᶠ B : ℝ in atTop,
      Upper (A.quotient B) (A.degree * (B+1/2) + A.r) ∧
      Lower (A.quotient B) (A.degree * (B+1/2) - 2*A.r) := by
  have h (j : Fin A.r) : ∀ᶠ B : ℝ in atTop, 2 < (A.base B j).re + A.span B j ∧
      1 ≤ A.span B j := by
    filter_upwards [(tendsto_id.const_mul_atTop (A.hw j)).eventually
      (eventually_gt_atTop 2)] with B hB
    change 2 < A.weight j * B at hB
    simp only [base,span,Complex.sub_re,Complex.re_ofReal_mul,Complex.ofReal_re]
    constructor <;> linarith [A.hw j,A.hs j]
  filter_upwards [eventually_all.mpr h] with B hB
  let F := fun j => gammaRatio (A.base B j) (A.weight j) (A.span B j)
  have hu (j : Fin A.r) : Upper (F j) (A.span B j + 1) :=
    gamma_upper (by linarith [(hB j).1]) (by linarith [(hB j).2]) _
  have hl (j : Fin A.r) : Lower (F j) (A.span B j - 2) :=
    gamma_lower (hB j).1 (hB j).2 (A.hw j)
  constructor
  · simpa [sum_add_distrib,sum_span,quotient,F] using!
      (Upper.prod univ (F := F) (a := fun j => A.span B j + 1) (fun j _ => hu j))
  · simpa [sum_sub_distrib,sum_span,quotient,F,mul_comm] using!
      (Lower.prod univ (F := F) (a := fun j => A.span B j - 2) (fun j _ => hl j))

end Archimedean
/-- The bounded error in both exponents is independent of the line. -/
def DegreeGrowth (f : ℂ → ℂ) (d : ℝ) : Prop :=
  ∃ E : ℝ, ∀ᶠ B : ℝ in atTop,
    Upper (fun t => f (line (-B) t)) (d * (B+1/2) + E) ∧
    Lower (fun t => f (line (-B) t)) (d * (B+1/2) - E)

theorem Continuation.growth {a : Coeff} {m : ℕ} {g : ℂ → ℂ} {A : Archimedean}
    (h : Continuation a A m g) (ha : a 1 = 1) : DegreeGrowth (value m g) A.degree := by
  refine ⟨2*A.r,?_⟩
  filter_upwards [A.quotient_bounds,h.right_bound ha,eventually_gt_atTop 0] with B hq hf hB
  obtain ⟨hu,hl⟩ := hq
  let V := A.Q^(1+2*B)
  have hv : 0 < V := rpow_pos_of_pos A.hQ _
  constructor
  · obtain ⟨C,hC,hu⟩ := hu.mono
      (show A.degree*(B+1/2)+A.r ≤ A.degree*(B+1/2)+2*A.r by linarith)
    refine ⟨V*C*2,by positivity,fun t => ?_⟩
    rw [h.line_norm hB]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (hu t) hv.le) (hf t).2
      (norm_nonneg _) (by positivity)).trans
    change V * (C * _) * 2 ≤ _
    exact le_of_eq (by ring)
  · obtain ⟨C,hC,hl⟩ := hl
    refine ⟨C*2/V,by positivity,?_⟩
    filter_upwards [hl] with t ht
    apply ht.trans
    rw [h.line_norm hB]
    change C * ‖A.quotient B t‖ ≤ C*2/V * (V * ‖A.quotient B t‖ * _)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left (hf t).1 (norm_nonneg (A.quotient B t))]

namespace DegreeGrowth
variable {f g : ℂ → ℂ} {d e : ℝ}

theorem le (h : DegreeGrowth f d) (h' : DegreeGrowth g e)
    (he : ∀ᶠ B : ℝ in atTop, ∀ t : ℝ, f (line (-B) t) = g (line (-B) t)) : d ≤ e := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  by_contra! h
  have ht := ((tendsto_atTop_add_const_right atTop (1/2) tendsto_id).const_mul_atTop
    (sub_pos.mpr h)).eventually (eventually_gt_atTop (C+D))
  obtain ⟨B,hB,h₁,h₂,h₃⟩ := (ht.and (hC.and (hD.and he))).exists
  have hl := h₁.2
  simp_rw [h₃] at hl
  have hh := hl.le_upper h₂.1
  change C+D < (d-e)*(B+1/2) at hB
  linarith

theorem unique (h : DegreeGrowth f d) (h' : DegreeGrowth g e)
    (he : ∀ᶠ B : ℝ in atTop, ∀ t : ℝ, f (line (-B) t) = g (line (-B) t)) : d = e :=
  (h.le h' he).antisymm (h'.le h (he.mono fun _ hb t => (hb t).symm))

theorem mul (h : DegreeGrowth f d) (h' : DegreeGrowth g e) :
    DegreeGrowth (fun z => f z * g z) (d+e) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with B h₁ h₂
  constructor
  · exact (h₁.1.mul h₂.1).mono (by linarith)
  · exact (h₁.2.mul h₂.2).mono (by linarith)

end DegreeGrowth

end Selberg
