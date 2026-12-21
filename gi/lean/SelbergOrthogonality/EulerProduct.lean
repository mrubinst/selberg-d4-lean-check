module

public import SelbergOrthogonality.Construction
public import Mathlib.NumberTheory.EulerProduct.Basic

@[expose] public section

/-! # The Dirichlet series and Euler product on closed half planes -/

noncomputable section
open Real Filter Finset
open scoped Topology
namespace Selberg

theorem entire_identity {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {z : ℂ} (he : f =ᶠ[𝓝 z] g) : f = g :=
  AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) he

theorem unit_series (s : ℂ) : LSeriesHasSum (1 : Coeff) s 1 := by
  simpa [LSeriesHasSum] using hasSum_single (f := LSeries.term (1 : Coeff) s) 1 (fun n hn => by
    simp [LSeries.term_def₀,hn])

theorem Constructed.ne_one {a : Coeff} {d : Mode} {q : ℝ} {hq : 0 < q}
    (h : Constructed d hq a) : a ≠ 1 := by
  intro ha
  have he : continuation a d.k q = fun _ => 1 := by
    apply entire_identity h.entire.entire (differentiable_const _) (z := 2)
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds (show (2:ℂ) ∈ {z | 1 < z.re} by
      simp)] with s hs
    have hh := (continuation_series h.member.ramanujan d.k_pos hq s hs).LSeries_eq
    exact hh.symm.trans (by rw [ha]; exact (unit_series s).LSeries_eq)
  exact zero_ne_one ((continuation_zero a d.k q).symm.trans (congrFun he 0))

theorem term_mul {a : Coeff} (ha : a.IsMultiplicative) (s : ℂ)
    {m n : ℕ} (h : Nat.Coprime m n) :
    LSeries.term a s (m*n) = LSeries.term a s m * LSeries.term a s n := by
  simp only [LSeries.term_def₀ (show a 0 = 0 by simp), ha.map_mul_of_coprime h, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow]
  ring

theorem term_one {a : Coeff} (ha : a.IsMultiplicative) (s : ℂ) : LSeries.term a s 1 = 1 := by
  simp [ha.map_one]

theorem absSum_mono {a : Coeff} {r t : ℝ} (h : Summable (fun n : ℕ => ‖a n‖ / (n:ℝ)^r))
    (hr : r ≤ t) : Summable (fun n : ℕ => ‖a n‖ / (n:ℝ)^t) := by
  apply h.of_nonneg_of_le (fun n => by positivity)
  intro n
  by_cases hn : n = 0
  · simp [hn]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)) hr)

theorem hasProd_of_LSeries {a : Coeff} (ha : a.IsMultiplicative)
    {s u : ℂ} (hs : LSeriesHasSum a s u) :
    HasProd (fun p : Nat.Primes => ∑' e : ℕ, LSeries.term a s (p.val^e)) u := by
  have ht : HasSum (LSeries.term a s) u := hs
  have hh := EulerProduct.eulerProduct_hasProd (term_one ha s) (term_mul ha s)
    ht.summable.norm (LSeries.term_zero a s)
  rw [ht.tsum_eq] at hh
  exact hh

namespace Constructed
variable {a : Coeff} {d : Mode} {q : ℝ} {hq : 0 < q} (h : Constructed d hq a)

include h in
theorem product {r : ℝ} (hr : 0 < r) (hs : Summable (fun n : ℕ => ‖a n‖ / (n:ℝ)^r)) :
    AbsoluteProduct a (continuation a d.k q) r := by
  intro s hs'
  have hu := absSum_mono hs hs'
  have hh := mellin_series h.member.ramanujan d.k_pos hq s (hr.trans_le hs') hu
  refine ⟨hh,hu.comp_injective (Subtype.val_injective (p := Nat.Prime)),
    (hasProd_of_LSeries h.member.mult hh).congr_fun ?_⟩
  intro p
  rw [tsum_eq_sum (s := {0,1}) (fun j hj => by
    have hj' : 2 ≤ j := by simp only [mem_insert,mem_singleton] at hj; omega
    rw [LSeries.term_def₀ (show a 0 = 0 by simp),h.linear _ p.property _ hj',zero_mul]),
    sum_pair (by decide : (0:ℕ) ≠ 1),pow_zero,pow_one,term_one h.member.mult,
    LSeries.term_def₀ (show a 0 = 0 by simp)]

include h in
theorem product_one : AbsoluteProduct a (continuation a d.k q) 1 :=
  h.product zero_lt_one (by simpa using h.absSum)

end Constructed

end Selberg
