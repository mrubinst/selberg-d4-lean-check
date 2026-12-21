module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

/-! # Compactness for entire functions with a common growth bound

We take ultrafilter limits of the Taylor coefficients. Cauchy's estimate
gives a common geometric majorant on each disk. -/

noncomputable section
open Filter Metric
open scoped Topology
namespace Selberg.Selection

variable {ι : Type*} {U : Ultrafilter ι}

theorem finite_choice {α : Type*} [Finite α] {P : ι → α → Prop}
    (h : ∀ᶠ i in U.toFilter, ∃ a, P i a) : ∃ a, ∀ᶠ i in U.toFilter, P i a := by
  obtain ⟨a,ha⟩ := frequently_exists.mp h.frequently
  exact ⟨a,Ultrafilter.frequently_iff_eventually.mp ha⟩

theorem bounded_limit {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {f : ι → E} {C : ℝ} (h : ∀ᶠ i in U.toFilter, ‖f i‖ ≤ C) :
    ∃ x, Tendsto f U.toFilter (𝓝 x) := by
  have hh : closedBall (0:E) C ∈ U.map f := by
    apply Ultrafilter.mem_map.mpr
    exact h.mono fun i hi => mem_closedBall.mpr (by simpa using hi)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hh
  exact ⟨x,by rwa [Ultrafilter.coe_map] at hx⟩

def taylor (f : ℂ → ℂ) (n : ℕ) := (n.factorial:ℂ)⁻¹ * iteratedDeriv n f 0

theorem taylor_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {M : ℝ → ℝ} (hb : ∀ z, ‖f z‖ ≤ M ‖z‖) (n : ℕ) {R : ℝ} (hr : 0 < R) :
    ‖taylor f n‖ ≤ M R / R^n := by
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.diffContOnCl (s := ball 0 R)) (C := M R) (fun z hz => by
      simpa only [mem_sphere_zero_iff_norm.mp hz] using hb z)
  rw [taylor,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀
    (by exact_mod_cast n.factorial_pos : (0:ℝ) < n.factorial),← mul_div_assoc]
  exact hd

theorem taylor_sum {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    (∑' n, taylor f n * z^n) = f z := by
  apply HasSum.tsum_eq
  apply (Complex.hasSum_taylorSeries_on_ball hf.differentiableOn
    (mem_ball_zero_iff.mpr (lt_add_one ‖z‖))).congr_fun
  intro n
  simp only [taylor,sub_zero,smul_eq_mul]
  ring

theorem term_bound {c : ℂ} {M R : ℝ} {n : ℕ} (hc : ‖c‖ ≤ M / (2*R)^n)
    (hr : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ R) : ‖c * z^n‖ ≤ M * (1/2)^n := by
  rw [norm_mul,norm_pow]
  apply (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    ((norm_nonneg c).trans hc)).trans_eq
  rw [div_pow,one_pow,mul_pow]
  field_simp

theorem normal_family {f : ι → ℂ → ℂ} {M : ℝ → ℝ}
    (hf : ∀ᶠ i in U.toFilter, Differentiable ℂ (f i) ∧ ∀ z, ‖f i z‖ ≤ M ‖z‖) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, ‖g z‖ ≤ M ‖z‖) ∧
      ∀ z, Tendsto (fun i => f i z) U.toFilter (𝓝 (g z)) := by
  have h (n : ℕ) (R : ℝ) (hr : 0 < R) :
      ∀ᶠ i in U.toFilter, ‖taylor (f i) n‖ ≤ M R / R^n :=
    hf.mono fun _ hi => taylor_bound hi.1 hi.2 n hr
  choose c hc using fun n => bounded_limit (h n 1 one_pos)
  let g := fun z : ℂ => ∑' n : ℕ, c n * z^n
  have hs (R : ℝ) : Summable fun n : ℕ => M (2*R) * (1/2)^n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1:ℝ)/2 < 1)).mul_left _
  have ht (z : ℂ) : Tendsto (fun i => f i z) U.toFilter (𝓝 (g z)) := by
    have hr : 0 < ‖z‖ + 1 := by positivity
    have ht := tendsto_tsum_of_dominated_convergence
      (f := fun i n => taylor (f i) n * z^n) (g := fun n => c n * z^n)
      (hs (‖z‖+1)) (fun n => (hc n).mul_const (z^n))
      (hf.mono fun _ hi n => term_bound (taylor_bound hi.1 hi.2 n (by positivity)) hr
        (lt_add_one ‖z‖).le)
    exact ht.congr' (hf.mono fun _ hi => taylor_sum hi.1 z)
  refine ⟨g,fun z => ?_,fun z => le_of_tendsto (ht z).norm (hf.mono fun _ hi => hi.2 z),ht⟩
  have hr : 0 < ‖z‖ + 1 := by positivity
  have hd : DifferentiableOn ℂ g (ball 0 (‖z‖+1)) := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n w => c n * w^n) (hs _) (fun n => by fun_prop) isOpen_ball
    intro n w hw
    exact term_bound (le_of_tendsto (hc n).norm (h n _ (by positivity))) hr
      (mem_ball_zero_iff.mp hw).le
  exact hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)))

end Selberg.Selection
