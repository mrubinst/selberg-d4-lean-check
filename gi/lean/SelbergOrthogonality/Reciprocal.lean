module

public import SelbergOrthogonality.Exact
public import SelbergOrthogonality.Abscissa
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

/-! # An obstruction to products with reciprocal polynomial local factors -/

noncomputable section
open Real Finset Filter
namespace Selberg

def localFactor (a : Coeff) (p : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun j => a (p^j)

def ReciprocalAt (a : Coeff) (p : ℕ) : Prop :=
  ∃ P : Polynomial ℂ, localFactor a p * (P : PowerSeries ℂ) = 1

def EventuallyReciprocal (a : Coeff) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ReciprocalAt a p

theorem localFactor_mul (a b : Coeff) {p : ℕ} (hp : p.Prime) :
    localFactor (a*b) p = localFactor a p * localFactor b p := by
  apply PowerSeries.ext
  intro j
  simp only [localFactor,PowerSeries.coeff_mk,PowerSeries.coeff_mul,ArithmeticFunction.mul_apply]
  have hs := Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow hp.one_lt j
  have he := le_antisymm hs (by
    rintro ⟨u,v⟩ huv
    obtain ⟨huv,_⟩ := Nat.mem_divisorsAntidiagonal.mp huv
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show u ∣ p^j from ⟨v,huv.symm⟩)
    obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show v ∣ p^j from ⟨_,huv.symm.trans (mul_comm _ _)⟩)
    rw [← pow_add,Nat.pow_right_inj hp.one_lt] at huv
    exact mem_map.mpr ⟨(i,k),mem_antidiagonal.mpr huv,rfl⟩)
  rw [← he,sum_map]
  rfl

theorem ReciprocalAt.mul {a b : Coeff} {p : ℕ} (hp : p.Prime)
    (ha : ReciprocalAt a p) (hb : ReciprocalAt b p) : ReciprocalAt (a*b) p := by
  obtain ⟨P,hP⟩ := ha
  obtain ⟨Q,hQ⟩ := hb
  exact ⟨P*Q, by rw [localFactor_mul _ _ hp,Polynomial.coe_mul,mul_mul_mul_comm,hP,hQ,one_mul]⟩

theorem Constructed.factor {a : Coeff} {d : Mode} {q : ℝ} {hq : 0 < q}
    (h : Constructed d hq a) {p : ℕ} (hp : p.Prime) :
    localFactor a p = ((1 + Polynomial.C (a p) * Polynomial.X : Polynomial ℂ) : PowerSeries ℂ) := by
  apply PowerSeries.ext
  intro j
  simp only [localFactor,PowerSeries.coeff_mk,Polynomial.coeff_coe,Polynomial.coeff_add,
    Polynomial.coeff_one,Polynomial.coeff_C_mul,Polynomial.coeff_X]
  match j with
  | 0 => simp [h.member.mult.map_one]
  | 1 => simp
  | j+2 => simp [h.linear p hp _ (by omega : 2 ≤ j+2)]

theorem Constructed.not_reciprocal {a : Coeff} {d : Mode} {q : ℝ} {hq : 0 < q}
    (h : Constructed d hq a) {p : ℕ} (hp : p.Prime) (hn : a p ≠ 0) : ¬ ReciprocalAt a p := by
  rintro ⟨P,hP⟩
  rw [h.factor hp,← Polynomial.coe_mul,← Polynomial.coe_one] at hP
  have hh := congrArg (Polynomial.eval (-(a p)⁻¹)) (Polynomial.coe_injective ℂ hP)
  simp [hn] at hh

theorem EventuallyReciprocal.prod {ι : Type*} (s : Finset ι) (f : ι → Coeff)
    (hf : ∀ i, EventuallyReciprocal (f i)) : EventuallyReciprocal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    refine Eventually.of_forall fun p hp => ⟨1,?_⟩
    rw [Polynomial.coe_one,mul_one]
    apply PowerSeries.ext
    intro j
    rw [localFactor,PowerSeries.coeff_mk,PowerSeries.coeff_one,ArithmeticFunction.one_apply]
    simp [hp.one_lt.ne']
  | @insert i s hi ih =>
    rw [prod_insert hi]
    filter_upwards [hf i,ih] with p hp hq h
    exact (hp h).mul h (hq h)

theorem LargeExamples.no_reciprocals {a b : Coeff} (h : LargeExamples a b)
    (he : ExactProfile a b) : ¬ EventuallyReciprocal a ∧ ¬ EventuallyReciprocal b := by
  obtain ⟨_,_,_,ha,hb,_⟩ := h.common
  obtain ⟨S,hs,hp,h₁,h₂,_⟩ := he
  constructor
  · intro hr
    obtain ⟨N,hN⟩ := eventually_atTop.mp hr
    obtain ⟨p,hps,hn⟩ := hs.exists_gt N
    have hpr := hp p hps
    have hl := log_pos (Nat.one_lt_cast.mpr hpr.one_lt : 1 < (p:ℝ))
    exact ha.not_reciprocal hpr (by rw [(h₁ p hpr).1 hps]; exact_mod_cast
      (by positivity : 1 * log (p:ℝ) ^ 20 ≠ 0)) (hN p hn.le hpr)
  · intro hr
    obtain ⟨N,hN⟩ := eventually_atTop.mp hr
    obtain ⟨p,hps,hn⟩ := hs.exists_gt N
    have hpr := hp p hps
    have hl := log_pos (Nat.one_lt_cast.mpr hpr.one_lt : 1 < (p:ℝ))
    exact hb.not_reciprocal hpr (by rw [(h₂ p hpr).1 hps]; exact_mod_cast
      (by positivity : (-1) * log (p:ℝ) ^ 20 ≠ 0)) (hN p hn.le hpr)

/-- Equality on a real tail suffices. Each factor may have its own
finite set of exceptional primes. -/
def ReciprocalProduct (a : Coeff) : Prop :=
  ∃ (m : ℕ) (f : Fin m → Coeff), (∀ i, EventuallyReciprocal (f i)) ∧
    ∀ᶠ x : ℝ in atTop, (∀ i, LSeriesSummable (f i) x) ∧
      LSeries a x = ∏ i, LSeries (f i) x

theorem ReciprocalProduct.eventually {a : Coeff} (h : ReciprocalProduct a)
    (ha : LSeries.abscissaOfAbsConv a < ⊤) : EventuallyReciprocal a := by
  obtain ⟨m,f,hf,he⟩ := h
  have hsum : ∀ᶠ x : ℝ in atTop, LSeriesHasSum (∏ i, f i : Coeff) x (LSeries a x) := by
    filter_upwards [he] with x hx
    rw [hx.2]
    suffices ∀ s : Finset (Fin m), LSeriesHasSum (∏ i ∈ s, f i : Coeff) x (∏ i ∈ s, LSeries (f i) x)
      from this univ
    intro s
    induction s using Finset.induction_on with
    | empty => rw [prod_empty,prod_empty]; exact unit_series (x : ℂ)
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      exact ArithmeticFunction.LSeriesHasSum_mul (f := f i) (g := ∏ j ∈ s, f j) (hx.1 i).LSeriesHasSum ih
  obtain ⟨x,hx⟩ := hsum.exists
  have hb := hx.LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have heq : a = ∏ i, f i := by
    apply ArithmeticFunction.ext
    intro n
    by_cases hn : n = 0
    · simp [hn]
    exact LSeries.eq_of_LSeries_eventually_eq ha hb (hsum.mono fun _ h => h.LSeries_eq.symm) hn
  rw [heq]
  exact EventuallyReciprocal.prod univ f hf

theorem LargeExamples.no_products {a b : Coeff} (h : LargeExamples a b)
    (he : ExactProfile a b) : ¬ ReciprocalProduct a ∧ ¬ ReciprocalProduct b := by
  obtain ⟨ha,hb⟩ := h.no_reciprocals he
  exact ⟨fun hh => ha (ReciprocalProduct.eventually hh (by rw [h.abscissae.1]; exact_mod_cast EReal.coe_lt_top 1)),
    fun hh => hb (ReciprocalProduct.eventually hh (by rw [h.abscissae.2]; exact_mod_cast EReal.coe_lt_top 1))⟩

end Selberg
