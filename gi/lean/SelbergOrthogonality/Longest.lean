module

public import SelbergOrthogonality.UniformPair
public import SelbergOrthogonality.ParameterBounds

@[expose] public section

/-! # Factorizations of maximal length and the least common parameter bound -/

noncomputable section
open Real Filter Finset
namespace Selberg.Selection
open scoped Classical

def Decomposition (a : Coeff) {m : ℕ} (f : Fin m → Coeff) : Prop :=
  (∀ i, Member (f i) ∧ f i ≠ 1) ∧ ∏ i, f i = a

def lengths (a : Coeff) (m : ℕ) := ∃ f : Fin m → Coeff, Decomposition a f

def maxLength (a : Coeff) := Nat.findGreatest (lengths a) ⌊degree a⌋₊

variable {a : Coeff} {m : ℕ} {f : Fin m → Coeff}

theorem Decomposition.le_degree (hf : Decomposition a f) : (m:ℝ) ≤ degree a := by
  rw [← hf.2,(hasDegree_finset univ f (fun i => (hf.1 i).1)).eq]
  simpa using (sum_le_sum (s := univ) (fun i _ => degree_gap _ (hf.1 i).1 (hf.1 i).2))

theorem Decomposition.le_max (hf : Decomposition a f) : m ≤ maxLength a :=
  Nat.le_findGreatest (Nat.le_floor hf.le_degree) (show lengths a m from ⟨f,hf⟩)

theorem length_one (ha : Member a) (hn : a ≠ 1) : lengths a 1 :=
  ⟨fun _ => a,fun _ => ⟨ha,hn⟩,by simp⟩

theorem length_pos (ha : Member a) (hn : a ≠ 1) : 0 < maxLength a := by
  obtain ⟨_,hf⟩ := length_one ha hn
  exact hf.le_max

theorem max_length (ha : Member a) (hn : a ≠ 1) : lengths a (maxLength a) := by
  obtain ⟨f,hf⟩ := length_one ha hn
  exact Nat.findGreatest_spec (Nat.le_floor hf.le_degree) (length_one ha hn)

theorem Decomposition.split (hf : Decomposition a f) (i : Fin m) {b c : Coeff}
    (hb : Member b) (hc : Member c) (he : f i = b*c) (hb' : b ≠ 1) (hc' : c ≠ 1) :
    lengths a (m+1) := by
  let g : Fin m → Coeff := Function.update f i c
  let u : Fin (m+1) → Coeff := Fin.cons b g
  refine ⟨u,?_,?_⟩
  · intro j
    refine Fin.cases (motive := fun j => Member (u j) ∧ u j ≠ 1) ⟨hb,hb'⟩ ?_ j
    intro k
    simp only [u,Fin.cons_succ,g,Function.update_apply]
    split
    · exact ⟨hc,hc'⟩
    exact hf.1 k
  · rw [Fin.prod_univ_succ]
    simp only [u,Fin.cons_zero,Fin.cons_succ,g]
    rw [prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,← mul_assoc,← he,
      mul_prod_erase _ _ (mem_univ i),hf.2]

theorem longest_primitive {f : Fin (maxLength a) → Coeff} (hf : Decomposition a f) :
    ∀ i, Primitive (f i) := by
  intro i
  refine ⟨(hf.1 i).1,(hf.1 i).2,?_⟩
  intro b c hb hc he
  by_contra! hn
  obtain ⟨_,hg⟩ := hf.split i hb hc he hn.1 hn.2
  exact Nat.not_succ_le_self _ hg.le_max

def Box (a : Coeff) (m B : ℕ) : Set (Fin m → Coeff) :=
  {f | (∀ j, Controlled B (f j)) ∧ ∏ j, f j = a}

theorem box_nonempty (hf : Decomposition a f) :
    ∃ B : ℕ, 3 ≤ B ∧ (Box a m B).Nonempty := by
  have h := eventually_all.mpr fun i => controlled_eventually (hf.1 i).1 (hf.1 i).2
  obtain ⟨B,hB,hc⟩ := ((eventually_ge_atTop 3).and h).exists
  exact ⟨B,hB,f,hc,hf.2⟩

theorem bounded_length (ha : Member a) (hn : a ≠ 1) :
    ∃ B : ℕ, 3 ≤ B ∧ (Box a (maxLength a) B).Nonempty := by
  obtain ⟨_,hf⟩ := max_length ha hn
  exact box_nonempty hf

def leastBound (ha : Member a) (hn : a ≠ 1) := Nat.find (bounded_length ha hn)

theorem leastBound_spec (ha : Member a) (hn : a ≠ 1) :
    3 ≤ leastBound ha hn ∧ (Box a (maxLength a) (leastBound ha hn)).Nonempty :=
  Nat.find_spec (bounded_length ha hn)

theorem leastBound_min (ha : Member a) (hn : a ≠ 1) {B : ℕ} (hB : 3 ≤ B)
    (h : (Box a (maxLength a) B).Nonempty) : leastBound ha hn ≤ B :=
  Nat.find_min' (bounded_length ha hn) ⟨hB,h⟩

end Selberg.Selection
