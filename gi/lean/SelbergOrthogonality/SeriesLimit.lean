module

public import SelbergOrthogonality.ArchLimit

@[expose] public section

/-! # Passage to the limit in Dirichlet series and the functional equation -/

noncomputable section
open Real Filter
open scoped Topology ComplexConjugate
namespace Selberg.Selection

variable {ι : Type*} {U : Ultrafilter ι} {B : ℕ} {a : ι → Coeff} {b : Coeff}

def CoeffLimit (U : Ultrafilter ι) (a : ι → Coeff) (b : Coeff) : Prop :=
  ∀ n, Tendsto (fun i => a i n) U.toFilter (𝓝 (b n))

def UniformGrowth (U : Ultrafilter ι) (a : ι → Coeff) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ i in U.toFilter, ∀ n : ℕ, ‖a i n‖ ≤ C * (n:ℝ)^ε

theorem UniformGrowth.exists_limit (h : UniformGrowth U a) : ∃ b, CoeffLimit U a b := by
  obtain ⟨C,hC⟩ := h 1 one_pos
  choose f hf using fun n => bounded_limit (hC.mono fun i hi => hi n)
  have hz : f 0 = 0 := tendsto_nhds_unique_of_eventuallyEq (hf 0)
    tendsto_const_nhds (Eventually.of_forall fun i => by simp)
  exact ⟨⟨f,hz⟩,hf⟩

theorem UniformGrowth.ramanujan (h : UniformGrowth U a) (ht : CoeffLimit U a b) :
    Ramanujan b := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  exact ⟨C,fun n => le_of_tendsto (ht n).norm (hC.mono fun _ hi => hi n)⟩

theorem UniformGrowth.series (h : UniformGrowth U a) (ht : CoeffLimit U a b)
    {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun i => LSeries (a i) s) U.toFilter (𝓝 (LSeries b s)) := by
  let ε := (s.re-1)/2
  obtain ⟨C,hC⟩ := h ε (by unfold ε; linarith)
  have hg := (Real.summable_nat_rpow.mpr (show ε-s.re < -1 by unfold ε; linarith)).mul_left C
  apply tendsto_tsum_of_dominated_convergence (f := fun i => LSeries.term (a i) s)
    (g := LSeries.term b s) hg
  · intro n
    have he (c : Coeff) := LSeries.term_def₀ (show c 0 = 0 by simp) s n
    simp only [he]
    exact (ht n).mul_const _
  filter_upwards [hC] with i hi n
  by_cases hn : n = 0
  · subst n
    have hC' : 0 ≤ C := by simpa using (norm_nonneg _).trans (hi 1)
    rw [LSeries.term_zero,norm_zero]
    positivity
  rw [norm_term,rpow_sub (by positivity : 0 < (n:ℝ)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hi n) (by positivity)

theorem continuation_limit {A : ι → Archimedean} {g : ι → ℂ → ℂ} {D : Archimedean}
    {G : ℂ → ℂ} {m : ℕ} (ha : ∀ᶠ i in U.toFilter, Continuation (a i) (A i) m (g i))
    (h : UniformGrowth U a) (ht : CoeffLimit U a b)
    (hd : Differentiable ℂ G) (ho : FiniteOrder G)
    (hg : ∀ z, Tendsto (fun i => g i z) U.toFilter (𝓝 (G z)))
    (hw : Tendsto (fun i => (A i).root) U.toFilter (𝓝 D.root))
    (hA : ∀ z : ℂ, 0 < z.re → Tendsto (fun i => (A i).factor z) U.toFilter (𝓝 (D.factor z))) :
    Continuation b D m G := by
  refine ⟨hd,ho,?_,?_⟩
  · intro s hs
    have he := tendsto_nhds_unique_of_eventuallyEq (h.series ht hs)
      ((hg s).div_const ((s-1)^m)) (ha.mono fun i hi => (hi.series s hs).LSeries_eq)
    rw [← he]
    exact ((h.ramanujan ht).summable hs).LSeriesHasSum
  intro s hs hs'
  have hv (z : ℂ) (hz : 0 < z.re) := (hA z hz).mul ((hg z).div_const ((z-1)^m))
  have hr := hv (1-conj s) (by simp; linarith)
  exact tendsto_nhds_unique_of_eventuallyEq (hv s hs)
    (hw.mul (Complex.continuous_conj.continuousAt.tendsto.comp hr))
    (ha.mono fun i hi => hi.equation s hs hs')

theorem analytic_limit (hB : 0 < B) (ha : ∀ᶠ i in U.toFilter, AnalyticBounds B (a i))
    (h : UniformGrowth U a) (ht : CoeffLimit U a b) : AnalyticBounds B b := by
  obtain ⟨A,hA⟩ := choose_eventually ha
  obtain ⟨g,hg⟩ := choose_eventually hA
  obtain ⟨D,hD,hw,hd⟩ := arch_limit hB (hg.mono fun _ hi => hi.1)
  obtain ⟨G,hG,ho,hl⟩ := normal_family (M := height B)
    (hg.mono fun _ hi => ⟨hi.2.1.entire,hi.2.2⟩)
  exact ⟨D,G,hD,continuation_limit (hg.mono fun _ hi => hi.2.1) h ht hG
    (height_order hB ho) hl hw hd,ho⟩

end Selberg.Selection
