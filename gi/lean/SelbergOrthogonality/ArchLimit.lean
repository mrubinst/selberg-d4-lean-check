module

public import SelbergOrthogonality.ParameterBounds
public import SelbergOrthogonality.NormalFamily

@[expose] public section

/-! # Limits of the archimedean factors on the right half-plane -/

noncomputable section
open Real Filter
open scoped Topology ComplexConjugate
namespace Selberg.Selection

variable {ι : Type*} {U : Ultrafilter ι} {B : ℕ}

theorem choose_eventually {α : Type*} {P : ι → α → Prop}
    (h : ∀ᶠ i in U.toFilter, ∃ a, P i a) : ∃ f : ι → α, ∀ᶠ i in U.toFilter, P i (f i) := by
  classical
  obtain ⟨_,x,_⟩ := h.exists
  refine ⟨fun i => if hi : ∃ a, P i a then hi.choose else x,?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

def wt (A : Archimedean) (j : ℕ) : ℝ := if h : j < A.r then A.weight ⟨j,h⟩ else 1
def sh (A : Archimedean) (j : ℕ) : ℂ := if h : j < A.r then A.shift ⟨j,h⟩ else 0

theorem factor_rank (A : Archimedean) {r : ℕ} (hr : A.r = r) (s : ℂ) :
    A.factor s = (A.Q:ℂ)^s * ∏ j : Fin r, Complex.Gamma (wt A j.val * s + sh A j.val) := by
  subst r
  unfold Archimedean.factor
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [wt,sh,i.isLt]

theorem interval_limit {f : ι → ℝ} {x y : ℝ} (hx : 0 ≤ x)
    (h : ∀ᶠ i in U.toFilter, x ≤ f i ∧ f i ≤ y) :
    ∃ a : ℝ, (x ≤ a ∧ a ≤ y) ∧ Tendsto f U.toFilter (𝓝 a) := by
  obtain ⟨a,ha⟩ := bounded_limit (C := y) (f := f)
    (h.mono fun i hi => by rw [norm_of_nonneg (hx.trans hi.1)]; exact hi.2)
  exact ⟨a,⟨ge_of_tendsto ha (h.mono fun _ hi => hi.1),
    le_of_tendsto ha (h.mono fun _ hi => hi.2)⟩,ha⟩

theorem arch_limit {A : ι → Archimedean} (hB : 0 < B)
    (h : ∀ᶠ i in U.toFilter, ArchBounds B (A i)) :
    ∃ D : Archimedean, ArchBounds B D ∧
      Tendsto (fun i => (A i).root) U.toFilter (𝓝 D.root) ∧
      ∀ s : ℂ, 0 < s.re → Tendsto (fun i => (A i).factor s) U.toFilter (𝓝 (D.factor s)) := by
  have hb : 0 < (B:ℝ)⁻¹ := by positivity
  obtain ⟨r,hr⟩ := finite_choice (U := U) (P := fun i r => (A i).r = (r : Fin (B+1)).val)
    (h.mono fun _ hi => ⟨⟨_,Nat.lt_succ_of_le hi.rank⟩,rfl⟩)
  have hj (j : Fin r.val) : ∀ᶠ i in U.toFilter,
      ((B:ℝ)⁻¹ ≤ wt (A i) j ∧ wt (A i) j ≤ B) ∧
      0 ≤ (sh (A i) j).re ∧ ‖sh (A i) j‖ ≤ B := by
    filter_upwards [h,hr] with i hi he
    have hj : j.val < (A i).r := he.symm ▸ j.isLt
    simp only [wt,sh,dite_eq_left hj]
    exact ⟨hi.weights _,(A i).hs _,hi.shifts _⟩
  obtain ⟨Q,hQ,hQt⟩ := interval_limit hb.le (h.mono fun _ hi => hi.scale)
  choose w hw hwt using fun j => interval_limit hb.le ((hj j).mono fun _ hi => hi.1)
  choose v hvt using fun j => bounded_limit ((hj j).mono fun _ hi => hi.2.2)
  obtain ⟨ω,hω⟩ := bounded_limit (U := U) (f := fun i => (A i).root)
    (Eventually.of_forall fun i => (A i).hr.le)
  have hω' : ‖ω‖ = 1 := tendsto_nhds_unique_of_eventuallyEq hω.norm tendsto_const_nhds
    (Eventually.of_forall fun i => (A i).hr)
  have hv (j : Fin r.val) : 0 ≤ (v j).re := ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp (hvt j)) ((hj j).mono fun _ hi => hi.2.1)
  let D : Archimedean := ⟨Q,hb.trans_le hQ.1,r.val,w,v,fun j => hb.trans_le (hw j).1,hv,ω,hω'⟩
  refine ⟨D,⟨Nat.le_of_lt_succ r.isLt,hQ,hw,fun j =>
    le_of_tendsto (hvt j).norm ((hj j).mono fun _ hi => hi.2.2)⟩,hω,?_⟩
  intro s hs
  have ht (j : Fin r.val) :
      Tendsto (fun i => Complex.Gamma (wt (A i) j * s + sh (A i) j)) U.toFilter
        (𝓝 (Complex.Gamma (w j * s + v j))) := by
    have hpos : 0 < (w j * s + v j).re := by
      rw [Complex.add_re,Complex.re_ofReal_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos (D.hw j) hs) (hv j)
    apply (Complex.differentiableAt_Gamma _ (fun m he => by
      rw [he,Complex.neg_re,Complex.natCast_re] at hpos
      exact (neg_nonpos.mpr (Nat.cast_nonneg m)).not_gt hpos)).continuousAt.tendsto.comp
    exact ((hwt j).ofReal.mul_const s).add (hvt j)
  have hQp := hQt.ofReal.cpow (tendsto_const_nhds (x := s)) (Complex.ofReal_mem_slitPlane.mpr D.hQ)
  exact (hQp.mul (tendsto_finsetProd Finset.univ (fun j _ => ht j))).congr'
    (hr.mono fun i hi => (factor_rank _ hi s).symm)

end Selberg.Selection
