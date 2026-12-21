module

public import SelbergOrthogonality.Distinguished

@[expose] public section

/-! # The least scale for the ordered quadrature and the mixed contraction

The hypotheses below are stated for the discrete and continuous columns
of the single mixed operator. They give a specified pair of sign choices
in addition to the selection theorem for every pair satisfying Theorem 1.3.
-/

noncomputable section
open Real Filter Finset
open scoped Classical
namespace Selberg.LargeScale

/-- Nonemptiness of each of the forty prime windows in Section 4. -/
def Windows (L : ℕ) : Prop :=
  ∀ x : ℝ, Y L ≤ x → ∀ i : Fin Mode.large.order,
    ∃ p ∈ window (leftNode .large x i) (leftNode .large x i + Mode.large.width x),
      ¬ prescribedPrime p

theorem windows_eventually (h : PrimeError) : ∀ᶠ L : ℕ in atTop, Windows L := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.ordered_nodes .large)
  filter_upwards [(Y_top.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop X]
    with L hl x hx i
  obtain ⟨A,ha⟩ := hX x (hl.trans hx)
  obtain ⟨hc,_⟩ := ha.2
  have hw := Mode.large.width_pos A.base_pos
  have hlog := log_pos (one_lt_two.trans_le A.base)
  have hp : (0:ℝ) < A.M := lt_of_lt_of_le (by positivity) A.size
  obtain ⟨p,hp⟩ := card_pos.mp ((Nat.cast_pos.mp hp).trans_le (hc i))
  obtain ⟨hp,hn⟩ := mem_filter.mp hp
  exact ⟨p,hp,fun h' => hn (prescribed_chosen h')⟩

/-- Scale conditions for the fixed point with ordered interpolation nodes. -/
structure Ready (L : ℕ) : Prop where
  base : 2 ≤ L
  start : exp 4 ≤ Y L / 2
  cap : ∀ p : ℕ, Y L ≤ (p:ℝ) → log p ^ 20 ≤ (p:ℝ)^((1:ℝ)/4)
  width : ∀ x : ℝ, Y L/2 ≤ x → 79 * Mode.large.width x ≤ x/2
  windows : Windows L
  contraction : ∃ A : Sampler .large (Y L), A.Ordered ∧ ∀ u, A.ColumnBound (q L) u

theorem ready_eventually (h : PrimeError) : ∀ᶠ L : ℕ in atTop, Ready L := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (log_rpow_small 20
    (by norm_num : (0:ℝ) < 1/4) zero_lt_one)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (Mode.large.width_small (C := 79)
    (by norm_num : (0:ℝ) < 1/2))
  have ht : Tendsto (fun L : ℕ => Y L) atTop atTop := Y_top.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,ht.eventually_ge_atTop (2 * exp 4),
    ht.eventually_ge_atTop X,ht.eventually_ge_atTop (2 * Z),windows_eventually h,
    ht.eventually (h.ordered_sampler .large),tendsto_natCast_atTop_atTop.eventually (columns h)]
    with L hL he h₁ h₂ hw ⟨A,ha⟩ hc
  refine ⟨hL,by linarith,?_,?_,hw,A,ha,hc A⟩
  · intro p hp
    simpa only [one_mul] using hX p (h₁.trans hp)
  intro x hx
  linarith [hZ x (by linarith)]

def scale (h : PrimeError) : ℕ := Nat.find (ready_eventually h).exists

theorem scale_least (h : PrimeError) : IsLeast {L | Ready L} (scale h) :=
  ⟨Nat.find_spec (ready_eventually h).exists,fun _ hx => Nat.find_min' (ready_eventually h).exists hx⟩

/-- The defining equations for a prescription, with no choice of sampler
or correction function left as an argument. -/
def Solves (L : ℕ) (α : ℕ → ℝ) (a : Coeff) : Prop :=
  ∃ A : Sampler .large (Y L), A.Ordered ∧
    ∃ w, Within (Mode.large.allowance (Y L)) w ∧
      A.response (q L) (seed (Y L) (input L α) w) = w ∧
      a = coefficients (localValue (Y L) (input L α) w)

variable {L : ℕ} {α : ℕ → ℝ} {a : Coeff}

theorem Ready.pos (hL : Ready L) : 0 < (L:ℝ) := Nat.cast_pos.mpr (by have := hL.base; omega)

theorem Ready.start' (hL : Ready L) : exp 2 ≤ Y L := by
  linarith [hL.start,exp_pos 4,exp_le_exp.mpr (by norm_num : (2:ℝ) ≤ 4)]

theorem Ready.unique (hL : Ready L) (hα : Admissible L α) : ∃! a, Solves L α a := by
  obtain ⟨A,ha,hc⟩ := hL.contraction
  obtain ⟨w,⟨hw,he⟩,hu⟩ := A.fixed_unique hc hα.input_bound
  refine ⟨_,⟨A,ha,w,hw,he,rfl⟩,?_⟩
  rintro b ⟨B,hb,w',hw',he',rfl⟩
  rw [hb.unique ha] at he'
  rw [hu _ ⟨hw',he'⟩]

theorem Solves.spec (hs : Solves L α a) (hL : Ready L) (hα : Admissible L α) :
    Constructed .large (q_pos hL.pos) a ∧ Values L α a ∧
    Completed L (continuation a Mode.large.k (q L)) := by
  obtain ⟨A,ha,hc⟩ := hL.contraction
  obtain ⟨B,hb,w,hw,he,rfl⟩ := hs
  rw [hb.unique ha] at he
  have hv := hα.input_bound
  have hr := hv.ramanujan hw
  exact ⟨A.construct_fixed hL.start' hL.cap (q_pos hL.pos) hc hv hw he,
    hα.values hw,completed hL.pos hr (A.symmetry (q_pos hL.pos) hc hv hw he hr)⟩

def SignSolutions (L : ℕ) (F : ℤˣ → Coeff) :=
  Solves L (full 1) (F 1) ∧ Solves L (full (-1)) (F (-1))

theorem Ready.signs_unique (hL : Ready L) : ∃! F, SignSolutions L F := by
  obtain ⟨a,ha,hu⟩ := hL.unique (full_admissible _ (e := 1) (by simp))
  obtain ⟨b,hb,hv⟩ := hL.unique (full_admissible _ (e := -1) (by simp))
  refine ⟨signs a b,?_,?_⟩
  · dsimp only [SignSolutions]
    rw [signs_one,signs_neg]
    exact ⟨ha,hb⟩
  intro F hF
  funext ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [signs_one]; exact hu _ hF.1
  · rw [signs_neg]; exact hv _ hF.2

theorem SignSolutions.examples (h : PrimeError) (hL : Ready L)
    {F : ℤˣ → Coeff} (hF : SignSolutions L F) : Examples L F := by
  obtain ⟨ha,hv,hA⟩ := hF.1.spec hL (full_admissible _ (by simp))
  obtain ⟨hb,hw,hB⟩ := hF.2.spec hL (full_admissible _ (by simp))
  have he : signs (F 1) (F (-1)) = F := by
    funext ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact signs_one _ _
    · exact signs_neg _ _
  exact he ▸ examples_of_values h ha hv hA hb hw hB

end Selberg.LargeScale
