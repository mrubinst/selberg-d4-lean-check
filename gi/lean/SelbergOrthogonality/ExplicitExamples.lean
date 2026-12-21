module

public import SelbergOrthogonality.DyadicWeight
public import SelbergOrthogonality.Prescribe
public import SelbergOrthogonality.PairTheorems

@[expose] public section

/-! # The two functions with the prime values specified in Section 3 -/

noncomputable section
open Real Filter
namespace Selberg.LargeScale

def full (e : ℝ) (p : ℕ) := e * log p ^ 20

theorem full_admissible (L : ℝ) {e : ℝ} (he : |e| = 1) : Admissible L (full e) := by
  intro p _ _
  rw [full,abs_mul,he,one_mul,abs_of_nonneg (by positivity)]

theorem Values.profile {L e : ℝ} {a : Coeff} (ha : Values L (full e) a) :
    Profile (prescribedSet (Y L)) a e := by
  intro p hp
  refine ⟨fun hs => ha.prescribed p hs.1 hs.2,?_⟩
  intro hn
  by_cases hy : Y L ≤ (p:ℝ)
  · exact ha.other p hp (fun hs => hn ⟨hs,hy⟩)
  rw [ha.zero p hp (lt_of_not_ge hy),norm_zero]
  exact ordinary_nonneg _

/-- The same scale is used on both sides, including the entire completions. -/
structure Examples (L : ℝ) (F : ℤˣ → Coeff) : Prop where
  sums : LargeSums F
  values : ∀ ε, Values L (full ((ε:ℤˣ) : ℤ)) (F ε)
  completion : ∀ ε, Completed L (continuation (F ε) Mode.large.k (q L))
  product : ∀ ε, AbsoluteProduct (F ε) (continuation (F ε) Mode.large.k (q L)) 1
  exactValues : ExactProfile (F 1) (F (-1))
  noProduct : ∀ ε, ¬ ReciprocalProduct (F ε)
  uniform : UniformPair (F 1) (F (-1))

theorem examples_of_values (h : PrimeError) {L : ℝ} {hq : 0 < q L} {a b : Coeff}
    (ha : Constructed .large hq a) (ha' : Values L (full 1) a)
    (hA : Completed L (continuation a Mode.large.k (q L)))
    (hb : Constructed .large hq b) (hb' : Values L (full (-1)) b)
    (hB : Completed L (continuation b Mode.large.k (q L))) :
    Examples L (signs a b) := by
  obtain ⟨C,hC⟩ := h.prescribed_weight_from (Y L)
  have h₁ := ha'.profile
  have h₂ := hb'.profile
  have hab : LargeExamples a b := by
    refine ⟨⟨_,hq,by norm_num [Mode.k],ha,hb,ha.product_one,hb.product_one⟩,?_,?_,?_,?_⟩
    · simpa using h₁.pair_W h₁ hC
    · simpa using h₂.pair_W h₂ hC
    · simpa using h₁.pair_W h₂ hC
    · simpa using h₂.pair_W h₁ hC
  have hex : ExactProfile a b :=
    ⟨_,weight_infinite hC,fun _ hp => hp.1.1,h₁,h₂,C,hC⟩
  obtain ⟨hna,hnb⟩ := hab.no_products hex
  refine ⟨hab.largeSums,?_,?_,?_,?_,?_,?_⟩
  · intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa [signs_one] using ha'
    · simpa [signs_neg] using hb'
  · intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [signs_one]
    · rwa [signs_neg]
  · intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [signs_one]; exact ha.product_one
    · rw [signs_neg]; exact hb.product_one
  · rwa [signs_one,signs_neg]
  · intro ε
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rwa [signs_one]
    · rwa [signs_neg]
  · rw [signs_one,signs_neg]
    exact hab.uniform

theorem examples (h : PrimeError) :
    ∀ᶠ L : ℕ in atTop, ∃ F : ℤˣ → Coeff, Examples L F := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (prescribe h)] with L ⟨hq,hL⟩
  obtain ⟨a,ha,ha',hA⟩ := hL _ (full_admissible _ (e := 1) (by simp))
  obtain ⟨b,hb,hb',hB⟩ := hL _ (full_admissible _ (e := -1) (by simp))
  exact ⟨_,examples_of_values h ha ha' hA hb hb' hB⟩

end Selberg.LargeScale
