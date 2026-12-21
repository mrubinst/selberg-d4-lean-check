module

public import SelbergOrthogonality.Longest

@[expose] public section

/-! # The least Ramanujan constants, in order of increasing denominator -/

noncomputable section
open Real Filter
open scoped Classical
namespace Selberg.Selection

def delta (j : ℕ) : ℝ := (↑(j+2:ℕ) : ℝ)⁻¹

theorem delta_pos (j : ℕ) : 0 < delta j := by unfold delta; positivity

theorem delta_small {ε : ℝ} (hε : 0 < ε) : ∃ j, delta j ≤ ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (inv_eventually hε)
  exact ⟨N,hN (N+2) (by omega)⟩

def PowerBound {m : ℕ} (j K : ℕ) (f : Fin m → Coeff) : Prop :=
  ∀ i, ∀ n : ℕ, ‖f i n‖ ≤ (K:ℝ) * (n:ℝ)^delta j

variable {a : Coeff} {m B : ℕ}

structure Stage (a : Coeff) (m B : ℕ) where
  tuples : Set (Fin m → Coeff)
  feasible : tuples.Nonempty
  sub : tuples ⊆ Box a m B

namespace Stage
variable (S : Stage a m B) (j : ℕ)

theorem possible : ∃ K : ℕ, 0 < K ∧ ∃ f ∈ S.tuples, PowerBound j K f := by
  obtain ⟨f,hf⟩ := S.feasible
  have h (i : Fin m) : ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, ‖f i n‖ ≤ (K:ℝ)*(n:ℝ)^delta j := by
    obtain ⟨C,hC⟩ := ((S.sub hf).1 i).member.ramanujan _ (delta_pos j)
    filter_upwards [cast_eventually C] with K hK n
    exact (hC n).trans (mul_le_mul_of_nonneg_right hK (by positivity))
  obtain ⟨K,hK,hf'⟩ := ((eventually_gt_atTop 0).and (eventually_all.mpr h)).exists
  exact ⟨K,hK,f,hf,hf'⟩

def least := Nat.find (S.possible j)

theorem least_spec : 0 < S.least j ∧ ∃ f ∈ S.tuples, PowerBound j (S.least j) f :=
  Nat.find_spec (S.possible j)

theorem least_min {K : ℕ} (hK : 0 < K) {f : Fin m → Coeff} (hf : f ∈ S.tuples)
    (hh : PowerBound j K f) : S.least j ≤ K :=
  Nat.find_min' (S.possible j) ⟨hK,f,hf,hh⟩

def next : Stage a m B where
  tuples := {f | f ∈ S.tuples ∧ PowerBound j (S.least j) f}
  feasible := by
    obtain ⟨f,hf,hf'⟩ := (S.least_spec j).2
    exact ⟨f,hf,hf'⟩
  sub := fun _ hf => S.sub hf.1

end Stage

variable (h : (Box a m B).Nonempty)

def stage : ℕ → Stage a m B
  | 0 => ⟨_,h,Set.Subset.rfl⟩
  | j+1 => (stage j).next j

def constants (j : ℕ) := (stage h j).least j

theorem constants_pos (j : ℕ) : 0 < constants h j := ((stage h j).least_spec j).1

theorem stage_iff (k : ℕ) (f : Fin m → Coeff) : f ∈ (stage h k).tuples ↔
    f ∈ Box a m B ∧ ∀ j < k, PowerBound j (constants h j) f := by
  induction k with
  | zero => simp [stage]
  | succ k ih =>
    change (f ∈ (stage h k).tuples ∧ PowerBound k (constants h k) f) ↔ _
    rw [ih]
    constructor
    · rintro ⟨⟨hf,hh⟩,hk⟩
      refine ⟨hf,fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h'|rfl
      · exact hh j h'
      exact hk
    rintro ⟨hf,hh⟩
    exact ⟨⟨hf,fun j hj => hh j (by omega)⟩,hh k (by omega)⟩

theorem constants_min (j : ℕ) {K : ℕ} (hK : 0 < K) {f : Fin m → Coeff}
    (hf : f ∈ Box a m B) (h₁ : ∀ l < j, PowerBound l (constants h l) f)
    (h₂ : PowerBound j K f) : constants h j ≤ K :=
  (stage h j).least_min j hK ((stage_iff h j f).mpr ⟨hf,h₁⟩) h₂

def admissible : Set (Fin m → Coeff) :=
  {f | f ∈ Box a m B ∧ ∀ j, PowerBound j (constants h j) f}

theorem approximate : ∃ f : ℕ → Fin m → Coeff,
    (∀ k, f k ∈ Box a m B) ∧ ∀ j, ∀ᶠ k in atTop, PowerBound j (constants h j) (f k) := by
  choose f hf using fun k => (stage h k).feasible
  refine ⟨f,fun k => (stage h k).sub (hf k),fun j => ?_⟩
  filter_upwards [eventually_gt_atTop j] with k hk
  exact ((stage_iff h k _).mp (hf k)).2 j hk

end Selberg.Selection
