module

public import SelbergOrthogonality.LocalLimit
public import SelbergOrthogonality.RamanujanBounds

@[expose] public section

/-! # Nonempty compact sets of admissible ordered factorizations -/

noncomputable section
open Real Filter
open scoped Topology
namespace Selberg.Selection

/-- The coefficient topology throughout the selection argument. -/
scoped instance coeffTopology : TopologicalSpace Coeff :=
  .induced ((↑) : Coeff → (ℕ → ℂ)) inferInstance

theorem coeff_embedding : Topology.IsEmbedding ((↑) : Coeff → (ℕ → ℂ)) :=
  .induced (fun _ _ h => ArithmeticFunction.ext fun n => congrFun h n)

scoped instance coeffT2 : T2Space Coeff := coeff_embedding.t2Space

theorem continuous_coeff (n : ℕ) : Continuous (fun b : Coeff => b n) :=
  (continuous_apply n).comp coeff_embedding.continuous

variable {ι : Type*} {U : Ultrafilter ι} {a : Coeff} {m B : ℕ} {f : ι → Fin m → Coeff}

theorem coeffLimit_iff {b : Coeff} {u : ι → Coeff} :
    CoeffLimit U u b ↔ Tendsto u U.toFilter (𝓝 b) := by
  rw [coeff_embedding.isInducing.tendsto_nhds_iff,tendsto_pi_nhds]
  rfl

theorem power_growth {M : ℕ → ℕ}
    (hp : ∀ j, ∀ᶠ i in U.toFilter, PowerBound j (M j) (f i)) (l : Fin m) :
    UniformGrowth U (fun i => f i l) := by
  intro ε hε
  obtain ⟨j,hj⟩ := delta_small hε
  refine ⟨M j,?_⟩
  filter_upwards [hp j] with i hi n
  by_cases hn : n = 0
  · simp [hn]; positivity
  exact (hi l n).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)) hj)
    (by positivity))

theorem product_constant {g : Fin m → Coeff}
    (ht : ∀ j, CoeffLimit U (fun i => f i j) (g j))
    (hp : ∀ᶠ i in U.toFilter, ∏ j, f i j = a) : ∏ j, g j = a := by
  apply ArithmeticFunction.ext
  intro n
  exact tendsto_nhds_unique_of_eventuallyEq (CoeffLimit.prod ht Finset.univ n)
    tendsto_const_nhds (hp.mono fun i he => congrArg (fun u : Coeff => u n) he)

variable (h : (Box a m B).Nonempty) (hB : 0 < B)
include hB

theorem limit_admissible (hf : ∀ᶠ i in U.toFilter, f i ∈ Box a m B)
    (hp : ∀ j, ∀ᶠ i in U.toFilter, PowerBound j (constants h j) (f i)) :
    ∃ g ∈ admissible h, Tendsto f U.toFilter (𝓝 g) := by
  have hu := power_growth hp
  choose g hg using fun l => (hu l).exists_limit
  refine ⟨g,⟨⟨fun l => controlled_limit hB (hf.mono fun _ hi => hi.1 l) (hu l) (hg l),
    product_constant hg (hf.mono fun _ hi => hi.2)⟩,?_⟩,
    tendsto_pi_nhds.mpr fun l => coeffLimit_iff.mp (hg l)⟩
  intro j l n
  exact le_of_tendsto (hg l n).norm ((hp j).mono fun _ hi => hi l n)

theorem admissible_nonempty : (admissible h).Nonempty := by
  obtain ⟨f,hf,hp⟩ := approximate h
  obtain ⟨g,hg,_⟩ := limit_admissible h hB (U := Ultrafilter.of atTop) (f := f)
    (Eventually.of_forall hf) (fun j => (hp j).filter_mono (Ultrafilter.of_le _))
  exact ⟨g,hg⟩

theorem admissible_compact : IsCompact (admissible h) := by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro V hV
  have hh : ∀ᶠ f in V.toFilter, f ∈ admissible h := hV
  obtain ⟨g,hg,ht⟩ := limit_admissible h hB (U := V) (f := id)
    (hh.mono fun _ hi => hi.1) (fun j => hh.mono fun _ hi => hi.2 j)
  exact ⟨g,hg,tendsto_id'.mp ht⟩

end Selberg.Selection
