module

public import SelbergOrthogonality.Definitions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Prime coefficient pairings and products with repetitions -/

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg

theorem mem_primesTo {x : ℝ} {p : ℕ} :
    p ∈ primesTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  rw [primesTo, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp h⟩
  · rintro ⟨hp, h⟩
    exact ⟨⟨hp.one_lt.le, Nat.le_floor h⟩, hp⟩

theorem prime_mul {a b : Coeff} (ha : a 1 = 1) (hb : b 1 = 1)
    {p : ℕ} (hp : p.Prime) : (a * b) p = a p + b p := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => a x * b y),
    hp.divisors, sum_insert (by simpa using hp.ne_one.symm), sum_singleton]
  simp [ha, hb, Nat.div_self hp.pos, add_comm]

theorem prime_prod {ι : Type*} (s : Finset ι) (f : ι → Coeff) (h : ∀ i, f i 1 = 1)
    {p : ℕ} (hp : p.Prime) : (∏ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  suffices (∏ i ∈ s, f i) 1 = 1 ∧ (∏ i ∈ s, f i) p = ∑ i ∈ s, f i p from this.2
  induction s using Finset.induction_on with
  | empty => simp [ArithmeticFunction.one_apply_ne hp.ne_one]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prime_mul (h i) ih.1 hp, ih.2,
      ArithmeticFunction.mul_apply_one, h i, ih.1, one_mul]
    exact ⟨rfl, rfl⟩

theorem diag_nonneg (a : Coeff) (x : ℝ) : 0 ≤ diag a x := by
  unfold diag
  exact sum_nonneg fun _ _ => by positivity

theorem corr_self (a : Coeff) (x : ℝ) : corr a a x = (diag a x : ℂ) := by
  simp only [corr, diag, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast]

theorem corr_swap (a b : Coeff) (x : ℝ) : corr b a x = conj (corr a b x) := by
  simp only [corr, map_sum, map_div₀, map_mul, map_natCast, starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

theorem corr_re (a b : Coeff) (x : ℝ) :
    (corr a b x).re = ∑ p ∈ primesTo x, (a p * conj (b p)).re / (p : ℝ) := by
  rw [corr, Complex.re_sum]
  exact sum_congr rfl fun p _ => by rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]

/-- This inequality also picks an orientation on the same subsequence. -/
theorem corr_lower (a b : Coeff) (x : ℝ) :
    0 ≤ diag a x + diag b x + 2 * (corr a b x).re := by
  rw [diag, diag, corr_re, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_nonneg fun p _ => ?_
  rw [← mul_div_assoc, ← add_div, ← add_div, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_add]
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

/-- Expansion of the complex pairing, without grouping equal factors. -/
theorem corr_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → Coeff) (g : κ → Coeff)
    (hf : ∀ i, f i 1 = 1) (hg : ∀ k, g k 1 = 1) (x : ℝ) :
    corr (∏ i, f i) (∏ k, g k) x = ∑ t : ι × κ, corr (f t.1) (g t.2) x := by
  unfold corr
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_primesTo.mp hp).1
  rw [prime_prod univ f hf h, prime_prod univ g hg h, map_sum, sum_mul_sum,
    ← sum_div, ← univ_product_univ, sum_product]

def Factors (a : Coeff) : Prop :=
  ∃ m : ℕ, ∃ f : Fin m → Coeff, (∀ i, Primitive (f i)) ∧ ∏ i, f i = a

theorem Factors.one : Factors 1 :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩

theorem Primitive.factors {a : Coeff} (ha : Primitive a) : Factors a :=
  ⟨1, fun _ => a, fun _ => ha, by simp⟩

theorem Factors.mul {a b : Coeff} (ha : Factors a) (hb : Factors b) : Factors (a * b) := by
  obtain ⟨m, f, hf, rfl⟩ := ha
  obtain ⟨n, g, hg, rfl⟩ := hb
  refine ⟨m+n, Fin.append f g, ?_, ?_⟩
  · intro i
    refine Fin.addCases (motive := fun i => Primitive (Fin.append f g i)) ?_ ?_ i
    · intro j
      simpa using hf j
    · intro j
      simpa using hg j
  · rw [Fin.prod_univ_add]
    simp

/-- An additive degree with a positive gap at zero suffices for existence
of a primitive factorization. No cancellation or uniqueness is used. -/
theorem factors_of_degree (d : Coeff → ℝ)
    (gap : ∀ a, Member a → a ≠ 1 → 1 ≤ d a)
    (add : ∀ b c, Member b → Member c → d (b * c) = d b + d c)
    (a : Coeff) (ha : Member a) : Factors a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (d a)
  induction n generalizing a with
  | zero =>
    by_cases h : a = 1
    · exact h.symm ▸ Factors.one
    · have := gap a ha h
      simp at hn
      linarith
  | succ n ih =>
    by_cases h : a = 1
    · exact h.symm ▸ Factors.one
    by_cases hp : Primitive a
    · exact hp.factors
    have hsplit : ¬∀ b c : Coeff, Member b → Member c → a = b * c → b = 1 ∨ c = 1 :=
      fun h' => hp ⟨ha, h, h'⟩
    push Not at hsplit
    obtain ⟨b, c, hb, hc, rfl, hbn, hcn⟩ := hsplit
    rw [add b c hb hc, Nat.cast_succ] at hn
    exact (ih b hb (by linarith [gap c hc hcn])).mul (ih c hc (by linarith [gap b hb hbn]))

end Selberg
