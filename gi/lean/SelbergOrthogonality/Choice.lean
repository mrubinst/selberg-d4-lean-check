module

public import SelbergOrthogonality.Retained
public import SelbergOrthogonality.MainTheorems
public import SelbergOrthogonality.Minimize
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

/-! # Choosing one pair of distinct primitive factors -/

noncomputable section
open Real Filter
namespace Selberg.Selection

variable {m n : ℕ} {a b : Coeff}

theorem data_of_sums {F : ℤˣ → Coeff} (h : LargeSums F) : PairData (F 1) (F (-1)) := by
  obtain ⟨A,g,hd,hg⟩ := h.entire
  have hm (ε : ℤˣ) := (member_iff_selbergClass (F ε)).mpr (h.mem ε)
  have hd' (ε : ℤˣ) := ((hg ε).1.hasDegree (hm ε).mult.map_one).eq.trans hd
  have hn (ε : ℤˣ) : F ε ≠ 1 := by
    intro he
    have ht := hd' ε
    rw [he,hasDegree_one.eq] at ht
    norm_num at ht
  exact ⟨⟨hm _,hm _,hd' _,hd' _,hn _,hn _⟩,by simpa using h.pair 1 1,
    by simpa using h.pair (-1) (-1),by simpa using h.pair 1 (-1)⟩

abbrev Index (m n : ℕ) := Fin m ×ₗ Fin n

def region (f : Fin m → Coeff) (g : Fin n → Coeff) (x : ℝ) : Set (Index m n) :=
  {t | retained f x (ofLex t).1 ∧ retained g x (ofLex t).2}

def pairing (f : Fin m → Coeff) (g : Fin n → Coeff) (x : ℝ) (t : Index m n) :=
  (corr (f (ofLex t).1) (g (ofLex t).2) x).re

def minimizers (f : Fin m → Coeff) (g : Fin n → Coeff) (x : ℝ) :=
  {t ∈ region f g x | ∀ u ∈ region f g x, pairing f g x t ≤ pairing f g x u}

def recurring (f : Fin m → Coeff) (g : Fin n → Coeff) :=
  {t | ∃ᶠ k : ℕ in atTop, IsLeast (minimizers f g (2^k)) t}

def LargeAt (P Q : Coeff) (x : ℝ) : Prop :=
  (corr P Q x).re ≤ -(pairConstant*log x) ∧
    pairConstant*log x ≤ diag P x ∧ pairConstant*log x ≤ diag Q x

theorem first_exists {T : Type*} [Finite T] [LinearOrder T] {s : Set T}
    (h : s.Nonempty) : ∃ t, IsLeast s t := by
  obtain ⟨t,ht,hmin⟩ := Set.exists_min_image s id s.toFinite h
  exact ⟨t,ht,fun _ ht => hmin _ ht⟩

theorem retained_bound {f : Fin m → Coeff} {i : Fin m} {x : ℝ}
    (hm : (m:ℝ) ≤ 101) (hi : retained f x i)
    (hl : leading/2 * log x ≤ diag (∏ j, f j) x) :
    pairConstant * log x ≤ diag (f i) x := by
  have hh : 64 * (m:ℝ)^2 * diag (f i) x ≤ 64 * 101^2 * diag (f i) x := by
    have := diag_nonneg (f i) x
    gcongr
  unfold retained at hi
  unfold pairConstant
  linarith only [hl,hi,hh]

theorem minimizers_large (h : PairData a b) {f : Fin m → Coeff} {g : Fin n → Coeff}
    (hf : Decomposition a f) (hg : Decomposition b g) :
    ∀ᶠ x : ℝ in atTop, (∃ t, IsLeast (minimizers f g x) t) ∧
      ∀ t ∈ minimizers f g x, LargeAt (f (ofLex t).1) (g (ofLex t).2) x := by
  have hm := hf.le_degree.trans_eq h.members.2.2.1
  have hn := hg.le_degree.trans_eq h.members.2.2.2.1
  have hm' : 0 < (m:ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! he
    obtain rfl := Nat.eq_zero_of_le_zero he
    exact h.members.2.2.2.2.1 (by simpa using hf.2.symm)
  have hn' : 0 < (n:ℝ) := by
    apply Nat.cast_pos.mpr
    by_contra! he
    obtain rfl := Nat.eq_zero_of_le_zero he
    exact h.members.2.2.2.2.2 (by simpa using hg.2.symm)
  filter_upwards [W_precise h,W_bound h.positive,W_bound h.negative,
    tendsto_log_atTop.eventually_ge_atTop 1,W_top.eventually_gt_atTop 0]
    with x hw ha hb hl hx
  rw [← hf.2,← hg.2] at hw
  obtain ⟨i,j,hi,hj,hij⟩ := retained_pair hm' hn' (fun i => (hf.1 i).1.mult.map_one)
    (fun j => (hg.1 j).1.mult.map_one) hw.1 hw.2.1 hw.2.2 hx
  have ht : toLex (i,j) ∈ region f g x := ⟨hi,hj⟩
  constructor
  · apply first_exists
    exact Set.exists_min_image (region f g x) (pairing f g x) (Set.toFinite _) ⟨_,ht⟩
  intro t hmin
  refine ⟨((hmin.2 _ ht).trans hij).trans (neg_le_neg ?_),
    retained_bound hm hmin.1.1 (by rw [hf.2]; exact ha.1),
    retained_bound hn hmin.1.2 (by rw [hg.2]; exact hb.1)⟩
  rw [pairConstant,div_mul_eq_mul_div]
  have hw' : leading * log x ≤ W x :=
    le_add_of_nonneg_right (mul_nonneg secondary_pos.le (log_nonneg hl))
  apply div_le_div₀ hx.le hw' (by positivity)
  exact (show 2*(m:ℝ)*n ≤ 2*101*101 by gcongr).trans (by norm_num)

/-- At each sufficiently large dyadic cutoff choose the first minimizer
in lexicographic order. The first pair occurring infinitely often is unique. -/
theorem recurring_unique (h : PairData a b) {f : Fin m → Coeff} {g : Fin n → Coeff}
    (hf : Decomposition a f) (hg : Decomposition b g) :
    ∃! t, IsLeast (recurring f g) t := by
  have hh := dyadic_top.eventually (minimizers_large h hf hg)
  have ex : ∃ᶠ k : ℕ in atTop, ∃ t, IsLeast (minimizers f g (2^k)) t :=
    (hh.mono fun _ hk => hk.1).frequently
  have hn : (recurring f g).Nonempty := frequently_exists.mp ex
  obtain ⟨t,ht⟩ := first_exists hn
  exact ⟨t,ht,fun _ hu => hu.unique ht⟩

theorem recurring_large (h : PairData a b) {f : Fin m → Coeff} {g : Fin n → Coeff}
    (hf : Decomposition a f) (hg : Decomposition b g) {t : Index m n}
    (ht : t ∈ recurring f g) :
    ∃ᶠ k : ℕ in atTop, IsLeast (minimizers f g (2^k)) t ∧
      LargeAt (f (ofLex t).1) (g (ofLex t).2) (2^k) := by
  change ∃ᶠ k : ℕ in atTop, IsLeast (minimizers f g (2^k)) t at ht
  have hh := dyadic_top.eventually (minimizers_large h hf hg)
  exact (ht.and_eventually hh).mono fun _ hk => ⟨hk.1,hk.2.2 t hk.1.1⟩

theorem frequent_distinct {P Q : Coeff}
    (h : ∃ᶠ k : ℕ in atTop, LargeAt P Q (2^k)) : P ≠ Q := by
  rintro rfl
  obtain ⟨k,hk,hl⟩ :=
    (h.and_eventually (dyadic_top.eventually (tendsto_log_atTop.eventually_gt_atTop 0))).exists
  have hc := hk.1
  rw [corr_self,Complex.ofReal_re] at hc
  exact (diag_nonneg _ _).not_gt (hc.trans_lt (neg_neg_of_pos (mul_pos pairConstant_pos hl)))

variable (h : PairData a b)

/-- The two longest ordered factorizations selected by successive minima. -/
def U := factors h.members.1 h.members.2.2.2.2.1
def V := factors h.members.2.1 h.members.2.2.2.2.2

theorem U_decomp : Decomposition a (U h) := factors_decompose _ _
theorem V_decomp : Decomposition b (V h) := factors_decompose _ _

def indexPair : Index (maxLength a) (maxLength b) :=
  (recurring_unique h (U_decomp h) (V_decomp h)).exists.choose

theorem indexPair_least : IsLeast (recurring (U h) (V h)) (indexPair h) :=
  (recurring_unique h (U_decomp h) (V_decomp h)).exists.choose_spec

def P := U h (ofLex (indexPair h)).1
def Q := V h (ofLex (indexPair h)).2

theorem chosen_cutoffs :
    ∃ᶠ k : ℕ in atTop, IsLeast (minimizers (U h) (V h) (2^k)) (indexPair h) ∧
      LargeAt (P h) (Q h) (2^k) :=
  recurring_large h (U_decomp h) (V_decomp h) (indexPair_least h).1

theorem chosen_pair : Simultaneous (P h) (Q h) := by
  have hf : ∃ᶠ k : ℕ in atTop, LargeAt (P h) (Q h) (2^k) :=
    (chosen_cutoffs h).mono fun _ hk => hk.2
  exact ⟨longest_primitive (U_decomp h) _,longest_primitive (V_decomp h) _,
    frequent_distinct hf,pairConstant,pairConstant_pos,hf⟩

/-- A description not referring to any choice of the ordered factorizations
or of the index pair. -/
def Specifies (p q : Coeff) : Prop :=
  ∃ (f : Fin (maxLength a) → Coeff) (g : Fin (maxLength b) → Coeff),
    Canonical h.members.1 h.members.2.2.2.2.1 f ∧
    Canonical h.members.2.1 h.members.2.2.2.2.2 g ∧
    ∃ t, IsLeast (recurring f g) t ∧ p = f (ofLex t).1 ∧ q = g (ofLex t).2

theorem specifies_iff (p q : Coeff) :
    Specifies h p q ↔ p = P h ∧ q = Q h := by
  constructor
  · rintro ⟨f,g,hf,hg,t,ht,rfl,rfl⟩
    have hf' : f = U h := (canonical_unique _ _).unique hf (factors_selected _ _)
    have hg' : g = V h := (canonical_unique _ _).unique hg (factors_selected _ _)
    subst f g
    rw [ht.unique (indexPair_least h)]
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,factors_selected _ _,factors_selected _ _,_,indexPair_least h,rfl,rfl⟩

theorem specified_unique : ∃! z : Coeff × Coeff, Specifies h z.1 z.2 := by
  refine ⟨(P h,Q h),(specifies_iff h _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro z hz
  obtain ⟨hp,hq⟩ := (specifies_iff h _ _).mp hz
  exact Prod.ext hp hq

/-- The minimizing pair, its primitivity in the global Euler formulation,
and the simultaneous violations, including the explicit common constant. -/
theorem specified_properties :
    PrimitiveFunction (P h) ∧ PrimitiveFunction (Q h) ∧ P h ≠ Q h ∧
      (∀ n : ℤ, ¬ DiagonalLaw (P h) n) ∧ (∀ n : ℤ, ¬ DiagonalLaw (Q h) n) ∧
      ¬ MixedLaw (P h) (Q h) ∧
      ∃ᶠ k : ℕ in atTop, IsLeast (minimizers (U h) (V h) (2^k)) (indexPair h) ∧
        pairConstant * log (2^k) ≤ min (diag (P h) (2^k))
          (min (diag (Q h) (2^k)) (-(corr (P h) (Q h) (2^k)).re)) := by
  have hp := chosen_pair h
  exact ⟨primitiveFunction_iff.mpr hp.1,primitiveFunction_iff.mpr hp.2.1,hp.2.2.1,
    hp.left.not_diagonal,hp.right.not_diagonal,hp.left.not_mixed,
    (chosen_cutoffs h).mono fun _ hk => ⟨hk.1,le_min hk.2.2.1
      (le_min hk.2.2.2 (le_neg_of_le_neg hk.2.1))⟩⟩

end Selberg.Selection
