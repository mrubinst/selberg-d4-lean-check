module

public import SelbergOrthogonality.Nodes
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-! # A measurable family of prime-supported quadrature rules -/

noncomputable section
open Real Filter Finset
namespace Selberg

def Mode.spread (d : Mode) := 4*d.span
def Mode.cost (d : Mode) := 32*d.lagBound
def Mode.variation (d : Mode) := (d.order:ℝ)*d.lagBound

theorem Mode.spread_ge (d : Mode) : 1 ≤ d.spread := by
  unfold spread; linarith [d.span_ge]
theorem Mode.spread_pos (d : Mode) : 0 < d.spread := zero_lt_one.trans_le d.spread_ge
theorem Mode.cost_pos (d : Mode) : 0 < d.cost := mul_pos (by norm_num) d.lagBound_pos
theorem Mode.variation_pos (d : Mode) : 0 < d.variation :=
  mul_pos (Nat.cast_pos.mpr d.order_pos) d.lagBound_pos

structure Sampler (d : Mode) (Y : ℝ) where
  D : ℝ → ℕ → ℝ
  base : 2 ≤ Y
  meas : ∀ p, Measurable fun x => D x p
  loc : ∀ {x p}, D x p ≠ 0 →
    Y ≤ x ∧ p.Prime ∧ ¬ chosen p ∧ x < p ∧ (p:ℝ) ≤ 4*x ∧ (p:ℝ)-x < d.spread*d.width x
  size : ∀ {x p}, D x p ≠ 0 → |D x p| ≤ d.cost * log p / d.width p
  variation : ∀ x, ∑' p, |D x p| ≤ d.variation
  poly : ∀ {x}, Y ≤ x → ∀ (z : ℝ) (f : ℝ → ℝ),
    ∑' p, D x p * polyApprox f d.order (z*x^d.α) (z*(p:ℝ)^d.α) = f (z*x^d.α)

namespace Nodes
variable {d : Mode} {s : ℝ} (A : Nodes d s)

theorem coeff_loc {x : ℝ} (hx : near s x) {p : ℕ} (hp : A.coeff x p ≠ 0) :
    p.Prime ∧ ¬ chosen p ∧ x < p ∧ (p:ℝ) ≤ 4*x ∧ (p:ℝ)-x < d.spread*d.width x := by
  obtain ⟨⟨a,i⟩,rfl⟩ := not_not.mp (mt (A.coeff_zero x (p := p)) hp)
  obtain ⟨h₁,h₂,h₃⟩ := A.location hx a i
  refine ⟨(A.primes a i).1,(A.primes a i).2,h₁,h₂, h₃.trans_lt ?_⟩
  obtain ⟨hx,hxs,hs⟩ := hx
  have hx' := zero_lt_one.trans_le hx
  have hw := d.width_double hx' hxs (by linarith)
  unfold Mode.spread
  linarith only [mul_le_mul_of_nonneg_left hw d.span_pos.le,mul_pos d.span_pos (d.width_pos hx')]

theorem coeff_size {x : ℝ} (hx : near s x) {p : ℕ} (hp : A.coeff x p ≠ 0) :
    |A.coeff x p| ≤ d.cost * log p / d.width p := by
  obtain ⟨z,rfl⟩ := not_not.mp (mt (A.coeff_zero x (p := p)) hp)
  have h := A.loc z.1 z.2
  have hs := A.base_pos
  have hs' := log_pos (one_lt_two.trans_le A.base)
  have hp' : s < (A.point z:ℝ) := h.1
  have hl := log_le_log hs hp'.le
  have hB := d.lagBound_pos
  have hW := d.width_pos hs
  have hw := d.width_double hs hp'.le h.2.1
  apply le_trans (A.coeff_at_bound hx z)
  calc
    _ ≤ d.lagBound / (d.width s / (16 * log s)) :=
      div_le_div_of_nonneg_left hB.le (by positivity) A.size
    _ = d.cost * log s / (2*d.width s) := by unfold Mode.cost; field_simp; ring
    _ ≤ _ := div_le_div₀ (mul_nonneg d.cost_pos.le (hs'.le.trans hl))
      (mul_le_mul_of_nonneg_left hl d.cost_pos.le) (d.width_pos (hs.trans hp')) hw
end Nodes

/-- The quadrature formula on each unit interval is fixed by the
increasing enumerations in the prime windows above that interval. -/
def Sampler.Ordered {d : Mode} {Y : ℝ} (A : Sampler d Y) : Prop :=
  ∀ x : ℝ, Y ≤ x → ∃ B : Nodes d (↑(⌊x⌋₊ + 1 : ℕ)), B.Ordered ∧ A.D x = B.coeff x

theorem Sampler.Ordered.unique {d : Mode} {Y : ℝ} {A B : Sampler d Y}
    (ha : A.Ordered) (hb : B.Ordered) : A = B := by
  have hd : A.D = B.D := by
    funext x p
    by_cases hx : Y ≤ x
    · obtain ⟨U,hu,hu'⟩ := ha x hx
      obtain ⟨V,hv,hv'⟩ := hb x hx
      rw [hu',hv',hu.unique hv]
    have hz (C : Sampler d Y) : C.D x p = 0 := by
      by_contra hn
      exact hx (C.loc hn).1
    rw [hz,hz]
  cases A
  cases B
  cases hd
  rfl

theorem PrimeError.ordered_sampler (h : PrimeError) (d : Mode) :
    ∀ᶠ Y : ℝ in atTop, ∃ A : Sampler d Y, A.Ordered := by
  classical
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.ordered_nodes d)
  let get (n : ℕ) (x : ℝ) (p : ℕ) := if hn : X ≤ (n:ℝ) then
    (hX n hn).choose.coeff x p else 0
  let idx (x : ℝ) := ⌊x⌋₊ + 1
  have ig : Measurable idx := measurable_id.nat_floor.add_const _
  filter_upwards [eventually_ge_atTop X,eventually_ge_atTop 2] with Y hY h₂
  let D (x : ℝ) (p : ℕ) := if Y ≤ x then get (idx x) x p else 0
  have hd {x : ℝ} (hx : Y ≤ x) :
      ∃ A : Nodes d (idx x), A.Ordered ∧ Nodes.near (idx x) x ∧ D x = A.coeff x := by
    have ht : x < (idx x:ℝ) := by simpa [idx] using Nat.lt_floor_add_one x
    have hn := hY.trans (hx.trans ht.le)
    refine ⟨(hX _ hn).choose,(hX _ hn).choose_spec,⟨by linarith,ht.le,?_⟩,?_⟩
    · simp only [idx,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (by linarith : 0 ≤ x)) _
    · funext p
      simp only [D,ite_eq_left hx,get,dite_eq_left hn]
  have hy {x : ℝ} {p : ℕ} (hp : D x p ≠ 0) : Y ≤ x := by
    by_contra h
    exact hp (ite_eq_right h)
  refine ⟨⟨D,h₂,?_,?_,?_,?_,?_⟩,?_⟩
  · intro p
    have hm : Measurable (fun z : ℝ × ℕ => get z.2 z.1 p) := by
      apply measurable_from_prod_countable_left
      intro n
      by_cases hn : X ≤ (n:ℝ)
      · simp only [get,dite_eq_left hn]
        exact ((hX _ hn).choose.coeff_continuous p).measurable
      · simp only [get,dite_eq_right hn]
        exact measurable_const
    exact Measurable.ite measurableSet_Ici (hm.comp (measurable_id.prodMk ig)) measurable_const
  · intro x p hp
    obtain ⟨A,_,hx,he⟩ := hd (hy hp)
    exact ⟨hy hp,A.coeff_loc hx (he ▸ hp)⟩
  · intro x p hp
    obtain ⟨A,_,hx,he⟩ := hd (hy hp)
    rw [he] at hp ⊢
    exact A.coeff_size hx hp
  · intro x
    by_cases hx : Y ≤ x
    · obtain ⟨A,_,hx,he⟩ := hd hx
      rw [he]
      exact A.coeff_variation hx
    · simp only [D,ite_eq_right hx,abs_zero,tsum_zero]
      exact d.variation_pos.le
  · intro x hx z f
    obtain ⟨A,_,_,he⟩ := hd hx
    rw [he]
    exact A.coeff_poly z f
  · intro x hx
    obtain ⟨A,ha,_,he⟩ := hd hx
    exact ⟨A,ha,he⟩

theorem PrimeError.sampler (h : PrimeError) (d : Mode) :
    ∀ᶠ Y : ℝ in atTop, Nonempty (Sampler d Y) :=
  (h.ordered_sampler d).mono (fun _ hY => ⟨hY.choose⟩)

namespace Sampler
variable {d : Mode} {Y : ℝ} (A : Sampler d Y)

include A in
theorem base_pos : 0 < Y := zero_lt_two.trans_le A.base

theorem supported {x : ℝ} {p : ℕ} (hp : A.D x p ≠ 0) :
    Y ≤ (p:ℝ) ∧ p.Prime ∧ ¬ chosen p := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := A.loc hp
  exact ⟨h₁.trans h₄.le,h₂,h₃⟩

theorem bounded {x : ℝ} {p : ℕ} (hp : A.D x p ≠ 0) :
    (p:ℝ) - d.spread * d.width p < x ∧ x ≤ p ∧ (p:ℝ)/4 ≤ x := by
  obtain ⟨h₁,_,_,h₂,h₃,h₄⟩ := A.loc hp
  have h := d.width_mono (A.base_pos.le.trans h₁) h₂.le
  exact ⟨by linarith only [h₄,mul_le_mul_of_nonneg_left h d.spread_pos.le],h₂.le,by linarith⟩

theorem prime_sum {x : ℝ} {f : ℕ → ℝ} (h : ∀ p, A.D x p = 0 → f p = 0) :
    Summable f := by
  apply summable_of_ne_finset_zero (s := primesTo (4*x))
  intro p hp
  apply h
  by_contra he
  have h' := A.loc he
  exact hp (mem_primesTo.mpr ⟨h'.2.1,h'.2.2.2.2.1⟩)

theorem point_sum {p : ℕ} {f : ℕ → ℝ} (h : ∀ n : ℕ, A.D n p = 0 → f n = 0) :
    Summable f := by
  apply summable_of_ne_finset_zero (s := range p)
  intro n hn
  apply h
  by_contra he
  exact hn (mem_range.mpr (Nat.cast_lt.mp (A.loc he).2.2.2.1))

theorem variation_sum_le (x : ℝ) (s : Finset ℕ) :
    ∑ p ∈ s, |A.D x p| ≤ d.variation := by
  apply le_trans _ (A.variation x)
  exact (A.prime_sum (x := x) (f := fun p => |A.D x p|) (fun _ h => by rw [h,abs_zero])).sum_le_tsum
    _ (fun p _ => abs_nonneg _)
end Sampler

end Selberg
