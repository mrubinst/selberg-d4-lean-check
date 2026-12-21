module

public import SelbergOrthogonality.Envelope
public import SelbergOrthogonality.Interpolation

@[expose] public section

/-! # Separated arrays of free primes -/

noncomputable section
open Real Filter Finset
namespace Selberg

namespace Mode
def α (d : Mode) := d.k⁻¹
theorem α_pos (d : Mode) : 0 < d.α := inv_pos.mpr d.k_pos
theorem α_le (d : Mode) : d.α ≤ 1 := by cases d <;> norm_num [α,k]
def span (d : Mode) : ℝ := 2*d.order+1
theorem span_ge (d : Mode) : 1 ≤ d.span := by unfold span; simp
theorem span_pos (d : Mode) : 0 < d.span := zero_lt_one.trans_le d.span_ge

theorem width_double (d : Mode) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hy' : y ≤ 2*x) :
    d.width y ≤ 2*d.width x := by
  rw [d.width_eq hx, d.width_eq (hx.trans_le hy), ← mul_div_assoc]
  exact div_le_div₀ (by positivity) hy' (by positivity) (rpow_le_rpow hx.le hy d.δ_pos.le)

theorem width_long (d : Mode) :
    ∀ᶠ s : ℝ in atTop, 2 * s^(7/10:ℝ) ≤ d.width s := by
  have ha : 0 < 1-d.δ-7/10 := by cases d <;> norm_num [δ]
  filter_upwards [(tendsto_rpow_atTop ha).eventually_ge_atTop 2, eventually_gt_atTop 0]
    with s hs hs'
  rwa [rpow_sub hs',le_div_iff₀ (by positivity)] at hs
end Mode

structure Nodes (d : Mode) (s : ℝ) where
  M : ℕ
  size : d.width s / (16 * log s) ≤ (M:ℝ)
  base : 2 ≤ s
  p : Fin M → Fin d.order → ℕ
  primes : ∀ a i, (p a i).Prime ∧ ¬ chosen (p a i)
  loc : ∀ a i, s < p a i ∧ (p a i:ℝ) ≤ 2*s ∧ (p a i:ℝ) - s ≤ 2*d.order*d.width s
  inj : ∀ i, Function.Injective fun a => p a i
  sep : ∀ a b i j, i < j → d.width s ≤ (p b j:ℝ) - p a i

def leftNode (d : Mode) (s : ℝ) (i : Fin d.order) := s + 2*(i.val:ℝ)*d.width s

def nodeSet (d : Mode) (s : ℝ) (i : Fin d.order) :=
  free (leftNode d s i) (leftNode d s i + d.width s)

/-- Use the increasing enumerations of the node sets, taking equally
many primes from each. The data are then uniquely determined by s. -/
def Nodes.Ordered {d : Mode} {s : ℝ} (A : Nodes d s) : Prop :=
  A.M = ⌈d.width s / (16 * log s)⌉₊ ∧
    ∃ h : ∀ i, A.M ≤ (nodeSet d s i).card,
      ∀ a i, A.p a i = (nodeSet d s i).orderEmbOfFin rfl (Fin.castLE (h i) a)

theorem Nodes.Ordered.unique {d : Mode} {s : ℝ} {A B : Nodes d s}
    (ha : A.Ordered) (hb : B.Ordered) : A = B := by
  cases A with
  | mk M _ _ p _ _ _ _ =>
    cases B with
    | mk M' _ _ p' _ _ _ _ =>
      have hm : M = M' := ha.1.trans hb.1.symm
      subst M'
      obtain ⟨h,hp⟩ := ha.2
      obtain ⟨h',hp'⟩ := hb.2
      have he : p = p' := by funext a i; exact (hp a i).trans (hp' a i).symm
      subst p'
      rfl

theorem PrimeError.ordered_nodes (h : PrimeError) (d : Mode) :
    ∀ᶠ s : ℝ in atTop, ∃ A : Nodes d s, A.Ordered := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp h.free_count
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop X,d.width_long,
    d.width_small (C := 2*d.order) one_pos] with s hs hs' hl hsmall
  have h₀ : 0 < s := by linarith
  have hw := d.width_pos h₀
  have hL : 0 < log s := log_pos (by linarith)
  let M := ⌈d.width s / (16 * log s)⌉₊
  have bounds (i : Fin d.order) : s ≤ leftNode d s i ∧
      leftNode d s i + d.width s ≤ s + 2*d.order*d.width s ∧
      leftNode d s i + d.width s ≤ 2*s := by
    have hi := (Nat.cast_le (α := ℝ)).mpr i.isLt
    rw [Nat.cast_succ] at hi
    have he : leftNode d s i + d.width s ≤ s + 2*d.order*d.width s := by
      unfold leftNode
      linarith only [mul_le_mul_of_nonneg_right hi hw.le,hw]
    exact ⟨le_add_of_nonneg_right (by positivity), he, by linarith⟩
  have size (i : Fin d.order) : M ≤ (nodeSet d s i).card := by
    obtain ⟨ha,_,hb⟩ := bounds i
    have hb' : leftNode d s i ≤ 2*s := by linarith
    have hpos := h₀.trans_le ha
    have hlog := hL.trans_le (log_le_log h₀ ha)
    have hwin : (leftNode d s i)^(7/10:ℝ) ≤ d.width s := by
      refine le_trans (rpow_le_rpow hpos.le hb' (by norm_num : (0:ℝ) ≤ 7/10)) ?_
      rw [mul_rpow zero_le_two h₀.le]
      exact le_trans (mul_le_mul_of_nonneg_right
        (rpow_le_self_of_one_le one_le_two (by norm_num)) (by positivity)) hl
    have hc := hX _ (hs'.trans ha) (leftNode d s i + d.width s)
      (by linarith) (by linarith)
    rw [add_sub_cancel_left] at hc
    apply Nat.ceil_le.mpr
    exact le_trans (div_le_div_of_nonneg_left hw.le (by positivity)
      (by linarith [log_double hs hb' hpos])) hc
  let p (a : Fin M) (i : Fin d.order) :=
    (nodeSet d s i).orderEmbOfFin rfl (Fin.castLE (size i) a)
  have mem (a : Fin M) (i : Fin d.order) : p a i ∈ nodeSet d s i :=
    (nodeSet d s i).orderEmbOfFin_mem rfl _
  refine ⟨⟨M,Nat.le_ceil _,hs,p,?_,?_,?_,?_⟩,rfl,size,fun _ _ => rfl⟩
  · intro a i
    exact ⟨(mem_free.mp (mem a i)).1.1,(mem_free.mp (mem a i)).2⟩
  · intro a i
    obtain ⟨_,hl,hu⟩ := (mem_free.mp (mem a i)).1
    obtain ⟨h₁,h₂,h₃⟩ := bounds i
    exact ⟨h₁.trans_lt hl,hu.trans h₃,by linarith only [hu,h₂]⟩
  · intro i
    exact ((nodeSet d s i).orderEmbOfFin rfl).injective.comp (Fin.castLE_injective _)
  · intro a b i j hij
    have h₁ := (mem_free.mp (mem a i)).1.2.2
    have h₂ := (mem_free.mp (mem b j)).1.2.1
    have hi : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
    unfold leftNode at h₁ h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hi hw.le]

theorem PrimeError.nodes (h : PrimeError) (d : Mode) :
    ∀ᶠ s : ℝ in atTop, Nonempty (Nodes d s) :=
  (h.ordered_nodes d).mono (fun _ hs => ⟨hs.choose⟩)

def Mode.lagBound (d : Mode) := (4*d.span/d.α)^d.order

theorem Mode.lagBound_pos (d : Mode) : 0 < d.lagBound :=
  pow_pos (div_pos (mul_pos (by norm_num) d.span_pos) d.α_pos) _

namespace Nodes
variable {d : Mode} {s : ℝ} (A : Nodes d s)
def point (z : Fin A.M × Fin d.order) := A.p z.1 z.2

include A in
theorem base_pos : 0 < s := lt_of_lt_of_le zero_lt_two A.base

theorem positive : 0 < (A.M:ℝ) := by
  have hl := log_pos (one_lt_two.trans_le A.base)
  exact lt_of_lt_of_le (div_pos (d.width_pos A.base_pos) (by positivity)) A.size

theorem point_injective : Function.Injective A.point := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  change A.p a i = A.p b j at h
  have hw := d.width_pos A.base_pos
  rcases lt_trichotomy i j with he|rfl|he
  · have h' := A.sep a b i j he
    rw [h,sub_self] at h'
    exact False.elim (hw.not_ge h')
  · exact Prod.ext (A.inj i h) rfl
  · have h' := A.sep b a j i he
    rw [h,sub_self] at h'
    exact False.elim (hw.not_ge h')

def coord (a : Fin A.M) (i : Fin d.order) : ℝ := (A.p a i:ℝ) ^ d.α

theorem coord_injective (a : Fin A.M) : Function.Injective (A.coord a) := by
  apply StrictMono.injective
  intro i j hij
  exact rpow_lt_rpow (by positivity : 0 ≤ (A.p a i:ℝ))
    (sub_pos.mp ((d.width_pos A.base_pos).trans_le (A.sep a a i j hij))) d.α_pos

def coeff (x : ℝ) : ℕ → ℝ :=
  Function.extend A.point (fun z => lag (A.coord z.1) (x^d.α) z.2 / A.M) 0

theorem coeff_at (x : ℝ) (z : Fin A.M × Fin d.order) :
    A.coeff x (A.point z) = lag (A.coord z.1) (x^d.α) z.2 / A.M :=
  A.point_injective.extend_apply _ _ z

theorem coeff_zero (x : ℝ) {p : ℕ} (h : ¬ ∃ z, A.point z = p) :
    A.coeff x p = 0 := Function.extend_apply' _ _ p h

theorem coeff_continuous (p : ℕ) : Continuous (fun x => A.coeff x p) := by
  by_cases h : ∃ z, A.point z = p
  · obtain ⟨z,rfl⟩ := h
    simp_rw [A.coeff_at]
    exact ((lag_continuous _ _).comp (continuous_rpow_const d.α_pos.le)).div_const _
  · simp_rw [A.coeff_zero _ h]
    exact continuous_const

def near (s x : ℝ) : Prop := 1 ≤ x ∧ x ≤ s ∧ s ≤ x+1

theorem location {x : ℝ} (hx : near s x) (a : Fin A.M) (i : Fin d.order) :
    x < A.p a i ∧ (A.p a i:ℝ) ≤ 4*x ∧ (A.p a i:ℝ)-x ≤ d.span * d.width s := by
  obtain ⟨hx,h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄,h₅⟩ := A.loc a i
  exact ⟨h₁.trans_lt h₃, by linarith, by
    unfold Mode.span
    linarith only [h₂,h₅,d.width_ge (hx.trans h₁)]⟩

theorem coeff_at_bound {x : ℝ} (hx : near s x) (z : Fin A.M × Fin d.order) :
    |A.coeff x (A.point z)| ≤ d.lagBound / A.M := by
  rw [A.coeff_at, abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact lag_geometric (zero_lt_one.trans_le hx.1) d.α_pos d.α_le
    (d.width_pos A.base_pos) d.span_ge (A.location hx z.1) (A.sep z.1 z.1) z.2

theorem sum_coeff {f : ℕ → ℝ} (hf : ∀ p, (¬ ∃ z, A.point z = p) → f p = 0) :
    HasSum f (∑ z, f (A.point z)) := by
  rw [← Finset.sum_image A.point_injective.injOn]
  exact hasSum_sum_of_ne_finset_zero (fun p hp => hf p (by simpa using hp))

theorem coeff_variation {x : ℝ} (hx : near s x) :
    ∑' p, |A.coeff x p| ≤ d.order * d.lagBound := by
  rw [(A.sum_coeff (f := fun p => |A.coeff x p|) (fun _ hp => by
    rw [A.coeff_zero x hp,abs_zero])).tsum_eq]
  apply le_trans (sum_le_sum fun z _ => A.coeff_at_bound hx z)
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul]
  have := A.positive
  exact le_of_eq (by field_simp)

theorem coeff_poly {x : ℝ} (z : ℝ) (f : ℝ → ℝ) :
    ∑' p, A.coeff x p * polyApprox f d.order (z*x^d.α) (z*(p:ℝ)^d.α) = f (z*x^d.α) := by
  let F (p : ℕ) := polyApprox f d.order (z*x^d.α) (z*(p:ℝ)^d.α)
  rw [(A.sum_coeff (f := fun p => A.coeff x p * F p) (fun _ hp => by
    rw [A.coeff_zero x hp,zero_mul])).tsum_eq,Fintype.sum_prod_type]
  calc
    _ = ∑ _a : Fin A.M, f (z*x^d.α) / A.M := by
      refine sum_congr rfl fun a _ => ?_
      have hh := lag_poly (A.coord_injective a) (x^d.α) z f
      rw [approx_self d.order_pos] at hh
      rw [← hh, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [A.coeff_at,div_mul_eq_mul_div]
      rfl
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ A.positive.ne']
end Nodes

end Selberg
