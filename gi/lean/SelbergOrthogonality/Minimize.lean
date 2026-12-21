module

public import SelbergOrthogonality.Compact

@[expose] public section

/-! # Successive minima on compact sets and a canonical ordered factorization -/

noncomputable section
open Set
namespace Selberg.Selection

section Minima
variable {X : Type*} (S : Set X) (u : ℕ → X → ℝ)

def minima : ℕ → Set X
  | 0 => S
  | k+1 => {x | x ∈ minima k ∧ IsMinOn (u k) (minima k) x}

def Selected (x : X) := ∀ k, x ∈ minima S u k

variable {S u}

theorem Selected.mem {x : X} (hx : Selected S u x) : x ∈ S := hx 0

theorem Selected.eq {x y : X} (hx : Selected S u x) (hy : Selected S u y) (k : ℕ) :
    u k x = u k y :=
  le_antisymm (isMinOn_iff.mp (hx (k+1)).2 y (hy k))
    (isMinOn_iff.mp (hy (k+1)).2 x (hx k))

variable [TopologicalSpace X]

theorem minima_nonempty (hs : IsCompact S) (hne : S.Nonempty)
    (hu : ∀ k, Continuous (u k)) (k : ℕ) :
    IsCompact (minima S u k) ∧ (minima S u k).Nonempty := by
  induction k with
  | zero => exact ⟨hs,hne⟩
  | succ k ih =>
    obtain ⟨x,hx,hmin⟩ := ih.1.exists_isMinOn ih.2 (hu k).continuousOn
    refine ⟨?_,x,hx,hmin⟩
    have he : minima S u (k+1) = minima S u k ∩ {y | u k y ≤ u k x} := by
      ext y
      exact ⟨fun h => ⟨h.1,isMinOn_iff.mp h.2 x hx⟩,fun h =>
        ⟨h.1,isMinOn_iff.mpr fun z hz => le_trans h.2 (isMinOn_iff.mp hmin z hz)⟩⟩
    rw [he]
    exact ih.1.inter_right (isClosed_le (hu k) continuous_const)

theorem selected_unique [T2Space X] (hs : IsCompact S) (hne : S.Nonempty)
    (hu : ∀ k, Continuous (u k))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, (∀ k, u k x = u k y) → x = y) :
    ∃! x, Selected S u x := by
  have h := minima_nonempty hs hne hu
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (minima S u) (fun _ _ hh => hh.1) (fun k => (h k).2) hs (fun k => (h k).1.isClosed)
  have ht : Selected S u x := mem_iInter.mp hx
  exact ⟨x,ht,fun y hy => hsep y hy.mem x ht.mem (hy.eq ht)⟩
end Minima

variable {a : Coeff} {m B : ℕ}

/-- Real part before imaginary part, increasing the factor index before
increasing the coefficient index. The first coefficient inspected is n=2. -/
def coordinate (hm : 0 < m) (k : ℕ) (f : Fin m → Coeff) : ℝ :=
  let z := f ⟨k/2 % m,Nat.mod_lt _ hm⟩ (k/2/m + 2)
  if k % 2 = 0 then z.re else z.im

theorem coordinate_continuous (hm : 0 < m) (k : ℕ) : Continuous (coordinate hm k) := by
  have h := (continuous_coeff (k/2/m + 2)).comp
    (continuous_apply (A := fun _ : Fin m => Coeff) ⟨k/2 % m,Nat.mod_lt _ hm⟩)
  unfold coordinate
  by_cases hk : k % 2 = 0
  · simpa only [ite_eq_left hk,Function.comp_def] using Complex.continuous_re.comp h
  simpa only [ite_eq_right hk,Function.comp_def] using Complex.continuous_im.comp h

theorem coordinate_separates (hm : 0 < m) {f g : Fin m → Coeff}
    (hf : ∀ i, f i 1 = 1) (hg : ∀ i, g i 1 = 1)
    (he : ∀ k, coordinate hm k f = coordinate hm k g) : f = g := by
  funext i
  apply ArithmeticFunction.ext
  intro n
  match n with
  | 0 => simp
  | 1 => rw [hf,hg]
  | n+2 =>
    let j := m*n+i.val
    have hj : j % m = i.val := by rw [show j = _ from rfl,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]
    have hj' : j / m = n := by
      rw [show j = _ from rfl,Nat.mul_add_div hm,Nat.div_eq_of_lt i.isLt,add_zero]
    have hi : (⟨j%m,Nat.mod_lt _ hm⟩ : Fin m) = i := Fin.ext hj
    apply Complex.ext
    · simpa only [coordinate,show 2*j/2 = j by omega,show 2*j%2 = 0 by omega,
        ite_true,hj',hi] using he (2*j)
    · simpa only [coordinate,show (2*j+1)/2 = j by omega,show (2*j+1)%2 ≠ 0 by omega,
        ↓reduceIte,hj',hi] using he (2*j+1)

theorem unique_tuple (hm : 0 < m) (hB : 0 < B) (h : (Box a m B).Nonempty) :
    ∃! f, Selected (admissible h) (coordinate hm) f := by
  apply selected_unique (admissible_compact h hB) (admissible_nonempty h hB)
    (coordinate_continuous hm)
  intro f hf g hg
  exact coordinate_separates hm (fun i => (hf.1.1 i).member.mult.map_one)
    (fun i => (hg.1.1 i).member.mult.map_one)

variable (ha : Member a) (hn : a ≠ 1)

def Canonical (f : Fin (maxLength a) → Coeff) :=
  Selected (admissible (leastBound_spec ha hn).2) (coordinate (length_pos ha hn)) f

theorem canonical_unique : ∃! f, Canonical ha hn f :=
  unique_tuple (length_pos ha hn) (by have := (leastBound_spec ha hn).1; omega)
    (leastBound_spec ha hn).2

def factors : Fin (maxLength a) → Coeff := (canonical_unique ha hn).exists.choose

theorem factors_selected : Canonical ha hn (factors ha hn) :=
  (canonical_unique ha hn).exists.choose_spec

theorem factors_decompose : Decomposition a (factors ha hn) := by
  have h := (Selected.mem (factors_selected ha hn)).1
  have hb := (leastBound_spec ha hn).1
  exact ⟨fun i => ⟨(h.1 i).member,(h.1 i).ne_one (by omega)⟩,h.2⟩

theorem factors_primitive : ∀ i, Primitive (factors ha hn i) :=
  longest_primitive (factors_decompose ha hn)

end Selberg.Selection
