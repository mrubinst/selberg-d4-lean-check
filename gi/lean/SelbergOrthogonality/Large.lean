module

public import SelbergOrthogonality.EulerProduct
public import SelbergOrthogonality.Amplitude
public import SelbergOrthogonality.StrongPair

@[expose] public section

/-! # Prescribed correlations in degree 101 -/

noncomputable section
open Real Filter Finset
namespace Selberg

def prescribed (φ : ℝ → ℝ) (t : ℝ) (p : ℕ) :=
  if |t * amplitude φ p| ≤ log p ^ 20 then t * amplitude φ p else 0

theorem prescribed_ok (φ : ℝ → ℝ) (t : ℝ) : Prescription .large (prescribed φ t) := by
  intro p hp
  simp only [Mode.cap,hp,↓reduceIte,Mode.σ,neg_zero,rpow_zero,mul_one,prescribed]
  split
  · assumption
  · rw [abs_zero]; positivity

theorem PrimeError.family (h : PrimeError) {φ : ℝ → ℝ} (hφ : Shape φ) :
    ∃ (q : ℝ) (hq : 0 < q) (a : ℝ → Coeff),
      (∀ t, Constructed .large hq (a t)) ∧
        (∀ t v : ℝ, PairAsymptotic (a t) (a v) (t*v) φ) := by
  obtain ⟨Y,q,hq,hY⟩ := (h.construct .large).exists
  choose w hw hc using fun t => hY (prescribed φ t) (prescribed_ok φ t)
  let a := fun t => coefficients (localValue Y (prescribed φ t) (w t))
  have hr (t : ℝ) : Realizes φ t (a t) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop Y),
      h.amplitude_bound hφ t] with p hp ht hpr
    unfold a coefficients
    rw [extend_prime _ hpr]
    refine ⟨fun hch => by rw [localValue,ite_eq_left hp,ite_eq_left hch,
      prescribed,ite_eq_left ht],fun hch => ?_⟩
    rw [Complex.norm_real,Real.norm_eq_abs]
    simpa only [Mode.cap,ite_eq_right hch] using (prescribed_ok φ t).cap' (hw t) hpr
  exact ⟨q,hq,a,hc,fun t v => (hr t).pair (hr v) h hφ⟩

def leading := log 2 ^ 39
def secondary := (39/2) * log 2 ^ 40

theorem leading_pos : 0 < leading := pow_pos (log_pos (by norm_num)) _

theorem secondary_pos : 0 < secondary := by
  have := log_pos (show (1:ℝ) < 2 by norm_num)
  unfold secondary
  positivity

theorem W_bound {a : Coeff} (ha : PairAsymptotic a a 1 W) :
    ∀ᶠ x : ℝ in atTop, (leading/2) * log x ≤ diag a x ∧ diag a x ≤ 2*(leading * log x) := by
  obtain ⟨C,hC⟩ := ha.diagonal
  filter_upwards [hC,(log_dominates_loglog leading_pos secondary).eventually
      (eventually_ge_atTop C),
    (tendsto_log_atTop.const_mul_atTop (half_pos leading_pos)).eventually (eventually_ge_atTop C),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx h₁ h₂ h₃
  change |diag a x - (leading * log x + secondary * log (log x))| ≤ C at hx
  have hm := mul_nonneg secondary_pos.le (log_nonneg h₃)
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]

theorem W_cross {a b : Coeff} (ha : PairAsymptotic a b (-1) W) :
    ∀ᶠ x : ℝ in atTop, (corr a b x).re ≤ -(leading*log x/2) := by
  obtain ⟨C,hC⟩ := ha
  filter_upwards [hC,
    (tendsto_log_atTop.const_mul_atTop (half_pos leading_pos)).eventually (eventually_ge_atTop C),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hx h₁ h₂
  have hh := (Complex.re_le_norm _).trans hx
  rw [Complex.sub_re,Complex.ofReal_re] at hh
  change (corr a b x).re - -1*(leading*log x + secondary*log (log x)) ≤ C at hh
  linarith [mul_nonneg secondary_pos.le (log_nonneg h₂)]

structure LargeExamples (a b : Coeff) : Prop where
  common : ∃ (q : ℝ) (hq : 0 < q), (arch Mode.large.k_pos hq).degree = 101 ∧
    Constructed .large hq a ∧ Constructed .large hq b ∧
    AbsoluteProduct a (continuation a Mode.large.k q) 1 ∧
    AbsoluteProduct b (continuation b Mode.large.k q) 1
  positive : PairAsymptotic a a 1 W
  negative : PairAsymptotic b b 1 W
  cross : PairAsymptotic a b (-1) W
  reverse : PairAsymptotic b a (-1) W

theorem PrimeError.large_examples (h : PrimeError) : ∃ a b, LargeExamples a b := by
  obtain ⟨q,hq,a,ha,hh⟩ := h.family shape_W
  refine ⟨a 1,a (-1),⟨q,hq,by norm_num [Mode.k],ha 1,ha (-1),(ha 1).product_one,
    (ha (-1)).product_one⟩,?_,?_,?_,?_⟩
  · simpa using hh 1 1
  · simpa using hh (-1) (-1)
  · simpa using hh 1 (-1)
  · simpa using hh (-1) 1

theorem LargeExamples.strong {a b : Coeff} (h : LargeExamples a b) : AllFactorizations a b := by
  apply all_factorizations leading_pos
  filter_upwards [W_bound h.positive,W_bound h.negative,W_cross h.cross] with x ha hb hc
  exact ⟨ha.2,hb.2,hc⟩

theorem LargeExamples.no_integer {a b : Coeff} (h : LargeExamples a b) : ¬ IntegerMainTerm := by
  obtain ⟨_,_,_,ha,_⟩ := h.common
  intro hi
  obtain ⟨n,hn⟩ := hi a ha.member
  exact not_diagonal_of_frequent (half_pos leading_pos)
    ((W_bound h.positive).mono fun _ he => he.1).frequently n hn

theorem PrimeError.arbitrary (h : PrimeError) :
    ∃ (q : ℝ) (hq : 0 < q) (a : ℝ → Coeff), (arch Mode.large.k_pos hq).degree = 101 ∧
      (∀ t, Constructed .large hq (a t)) ∧
      (∀ t v : ℝ, PairAsymptotic (a t) (a v) (t*v) (fun x => log (log x))) := by
  obtain ⟨q,hq,a,ha,hf⟩ := h.family shape_loglog
  exact ⟨q,hq,a,by norm_num [Mode.k],ha,hf⟩

end Selberg
