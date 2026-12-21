module

public import SelbergOrthogonality.Sparse
public import SelbergOrthogonality.PrimeProfile

@[expose] public section

/-! # Exact assignment of a prescribed main term up to bounded error

We distribute each dyadic increment equally over the selected primes in
that block. The error from stopping inside a block is at most one increment.
-/

noncomputable section
open Real Filter Finset
namespace Selberg

def Shape (φ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → y ≤ 2*x →
    φ x ≤ φ y ∧ φ y ≤ φ x + C

theorem shape_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Shape (fun x => a * log x + b * log (log x)) := by
  have h₂ := log_pos one_lt_two
  refine ⟨(a+b) * log 2 + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with x hx y hy hy'
  have h₀ : 0 < x := by linarith
  have h₁ : 0 < log x := log_pos (by linarith)
  have l₁ := log_le_log h₀ hy
  have l₂ := log_le_log h₁ l₁
  have u₁ := log_le_log (h₀.trans_le hy) hy'
  have u₂ := log_le_log (h₁.trans_le l₁) (log_double hx hy' (h₀.trans_le hy))
  rw [log_mul two_ne_zero h₀.ne'] at u₁
  rw [log_mul two_ne_zero h₁.ne'] at u₂
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left l₁ ha) (mul_le_mul_of_nonneg_left l₂ hb),
    by linarith only [mul_le_mul_of_nonneg_left u₁ ha, mul_le_mul_of_nonneg_left u₂ hb]⟩

theorem shape_W : Shape W := by
  have h := log_pos one_lt_two
  exact shape_linear (by positivity) (by positivity)

theorem shape_loglog : Shape (fun x => log (log x)) := by
  simpa using shape_linear (a := 0) (b := 1) le_rfl zero_le_one

def block (j : ℕ) := thin (2^j) (2^(j+1))

def index (p : ℕ) := Nat.log 2 (p-1)

theorem mem_block {j p : ℕ} (hp : chosen p) :
    p ∈ block j ↔ 2 ^ j < p ∧ p ≤ 2 ^ (j+1) := by
  rw [block, mem_thin, and_iff_left hp, and_iff_right (chosen_prime hp)]
  norm_cast

theorem index_eq {j p : ℕ} (hp : p ∈ block j) : index p = j := by
  obtain ⟨h₁,h₂⟩ := (mem_block (mem_thin.mp hp).2).mp hp
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)

theorem index_spec {p : ℕ} (hp : 1 < p) :
    (2:ℝ) ^ index p < p ∧ (p:ℝ) ≤ 2 ^ (index p+1) := by
  have h := Nat.pow_log_le_self 2 (show p-1 ≠ 0 by omega)
  have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p-1)
  unfold index
  norm_cast
  omega

theorem index_top : Tendsto (fun p : ℕ => (2:ℝ) ^ index p) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.atTop_mul_const
    (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_gt_atTop 1] with p hp
  have h := (index_spec hp).2
  rw [pow_succ] at h
  linarith

def amplitude (φ : ℝ → ℝ) (p : ℕ) :=
  let j := index p
  √((p:ℝ) * (φ (2^(j+1)) - φ (2^j)) / (block j).card)

def mass (φ : ℝ → ℝ) (x : ℝ) :=
  ∑ p ∈ primesTo x, if chosen p then (amplitude φ p)^2 / p else 0

theorem mass_mono (φ : ℝ → ℝ) : Monotone (mass φ) := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg (primesTo_mono h)
  intro p _ _
  split <;> positivity

theorem PrimeError.thin_double (h : PrimeError) :
    ∀ᶠ x : ℝ in atTop, x/(2^40 * log x^38) ≤ ((thin x (x*2)).card : ℝ) := by
  filter_upwards [h.thin_count, eventually_ge_atTop 1] with x hc hx
  have he := (hc (x*2) (by linarith [rpow_le_self_of_one_le hx (show (7/10:ℝ) ≤ 1 by norm_num)]) (by linarith)).1
  rwa [show x*2-x = x by ring] at he

theorem PrimeError.mass_step (h : PrimeError) {φ : ℝ → ℝ} (hφ : Shape φ) :
    ∀ᶠ j : ℕ in atTop,
      mass φ (2^(j+1)) - mass φ (2^j) = φ (2^(j+1)) - φ (2^j) := by
  obtain ⟨_,_,he⟩ := hφ
  filter_upwards [dyadic_top.eventually h.thin_double, dyadic_top.eventually he,
    dyadic_top.eventually (eventually_gt_atTop 1)] with j hj hφj h₁
  have h₂ : (2:ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ one_le_two (Nat.le_succ _)
  have h₃ := (hφj _ h₂ (by rw [pow_succ, mul_comm])).1
  have h₄ : 0 < ((block j).card : ℝ) := by
    rw [block, pow_succ]
    have hl := log_pos h₁
    exact lt_of_lt_of_le (by positivity) hj
  unfold mass
  rw [← sum_window _ h₂, ← sum_filter]
  change (∑ p ∈ block j, amplitude φ p ^ 2 / p) = _
  calc
    _ = ∑ _p ∈ block j, (φ (2^(j+1)) - φ (2^j)) / (block j).card := by
      refine sum_congr rfl ?_
      intro p hp
      have hp' : (0:ℝ) < p := by exact_mod_cast (mem_thin.mp hp).1.1.pos
      unfold amplitude
      rw [index_eq hp]
      dsimp
      rw [Real.sq_sqrt (by exact div_nonneg (mul_nonneg hp'.le (sub_nonneg.mpr h₃)) h₄.le)]
      field_simp
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ h₄.ne']

theorem PrimeError.mass_asymptotic (h : PrimeError) {φ : ℝ → ℝ} (hφ : Shape φ) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, |mass φ x - φ x| ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.mass_step hφ)
  obtain ⟨C,_,hC⟩ := hφ
  obtain ⟨M,hM⟩ := eventually_atTop.mp (dyadic_top.eventually hC)
  let E := mass φ (2^N) - φ (2^N)
  have hE (j : ℕ) (hj : N ≤ j) : mass φ (2^j) - φ (2^j) = E := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ i hi ih => linarith [hN i hi]
  refine ⟨|E| + C, ?_⟩
  filter_upwards [eventually_ge_atTop ((2:ℝ)^(max N M)),eventually_ge_atTop 1] with x hx hx'
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hx' one_lt_two
  have hm : max N M ≤ j := by
    by_contra! he
    exact hj'.not_ge ((pow_le_pow_right₀ one_le_two he).trans hx)
  obtain ⟨hn,hm⟩ := max_le_iff.mp hm
  have hl := (hM j hm x hj (by rw [mul_comm]; simpa [pow_succ] using hj'.le)).1
  have hu := (hM j hm _ (hj.trans hj'.le) (by rw [pow_succ, mul_comm])).2
  have hh := (hM j hm x hj (by rw [mul_comm]; simpa [pow_succ] using hj'.le)).2
  rw [abs_le]
  constructor <;> linarith [hE j hn,hE (j+1) (Nat.le_succ_of_le hn),
    mass_mono φ hj,mass_mono φ hj'.le,neg_le_abs E,le_abs_self E]

theorem PrimeError.amplitude_bound (h : PrimeError) {φ : ℝ → ℝ} (hφ : Shape φ) (t : ℝ) :
    ∀ᶠ p : ℕ in atTop, |t * amplitude φ p| ≤ log p ^ 20 := by
  obtain ⟨C,hC,he⟩ := hφ
  let K := √(C * 2^41)
  filter_upwards [index_top.eventually h.thin_double, index_top.eventually he,
    index_top.eventually (eventually_gt_atTop 1), eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (|t| * K)]
    with p hb hf hx hp ht
  let x := (2:ℝ)^index p
  have hx₀ : 0 < x := by unfold x; positivity
  have hl : 0 < log x := log_pos hx
  obtain ⟨hp₁,hp₂⟩ := index_spec hp
  rw [pow_succ] at hp₂
  have hm := log_le_log hx₀ hp₁.le
  have hv := (hf (x*2) (by change x ≤ x*2; linarith) (by change x*2 ≤ 2*x; linarith)).2
  have hb' : 0 < ((thin x (x*2)).card : ℝ) :=
    lt_of_lt_of_le (by change 0 < x/(2^40 * log x^38); positivity) hb
  have he' : amplitude φ p ≤ K * log x ^ 19 := by
    unfold amplitude block
    dsimp only
    rw [pow_succ, Real.sqrt_le_iff]
    constructor
    · unfold K; positivity
    have hK : K ^ 2 = C * 2^41 := Real.sq_sqrt (by positivity)
    rw [mul_pow, hK, div_le_iff₀ hb']
    calc
      _ ≤ (p:ℝ) * C := mul_le_mul_of_nonneg_left (by linarith only [hv]) (by positivity)
      _ ≤ (x*2)*C := mul_le_mul_of_nonneg_right hp₂ hC.le
      _ = C * 2^41 * (log x^19)^2 * (x/(2^40 * log x^38)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have ha : 0 ≤ amplitude φ p := Real.sqrt_nonneg _
  rw [abs_mul, abs_of_nonneg ha, pow_succ']
  calc
    _ ≤ |t| * (K * log x ^ 19) := mul_le_mul_of_nonneg_left he' (abs_nonneg _)
    _ = |t| * K * log x ^ 19 := by ring
    _ ≤ _ := mul_le_mul ht (pow_le_pow_left₀ hl.le hm _) (by positivity) (hl.le.trans hm)

/-- Agreement at all sufficiently large selected primes, with a
square-summable allowance at the other primes. -/
def Realizes (φ : ℝ → ℝ) (t : ℝ) (a : Coeff) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime →
    (chosen p → a p = ↑(t * amplitude φ p)) ∧ (¬ chosen p → ‖a p‖ ≤ ordinary p)

def PairAsymptotic (a b : Coeff) (t : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ‖corr a b x - ↑(t * φ x)‖ ≤ C

open scoped ComplexConjugate in
theorem Realizes.pair {φ : ℝ → ℝ} {t v : ℝ} {a b : Coeff}
    (ha : Realizes φ t a) (hb : Realizes φ v b) (h : PrimeError) (hφ : Shape φ) :
    PairAsymptotic a b (t*v) φ := by
  let δ (p : ℕ) := if p.Prime then (a p * conj (b p) / (p : ℂ) -
    ↑(t*v * (if chosen p then amplitude φ p ^ 2 / (p:ℝ) else 0))) else 0
  have hd : Summable δ := by
    apply Summable.of_norm_bounded_eventually_nat ordinary_sq_summable
    filter_upwards [ha,hb] with p hp hq
    unfold δ
    split
    next hpr =>
      by_cases hs : chosen p
      · rw [ite_eq_left hs, (hp hpr).1 hs, (hq hpr).1 hs, Complex.conj_ofReal]
        push_cast
        rw [show (↑t * ↑(amplitude φ p) * (↑v * ↑(amplitude φ p)) / (p:ℂ) -
          ↑t * ↑v * (↑(amplitude φ p) ^ 2 / (p:ℂ))) = 0 by ring, norm_zero]
        positivity
      · rw [ite_eq_right hs, mul_zero, Complex.ofReal_zero, sub_zero, norm_div, norm_mul,
          RCLike.norm_conj, Complex.norm_natCast, sq]
        exact div_le_div_of_nonneg_right (mul_le_mul ((hp hpr).2 hs) ((hq hpr).2 hs)
          (norm_nonneg _) (ordinary_nonneg _)) (by positivity)
    next => rw [norm_zero]; positivity
  obtain ⟨B,hB⟩ := h.mass_asymptotic hφ
  refine ⟨(∑' p, ‖δ p‖) + |t*v| * B, ?_⟩
  filter_upwards [hB] with x hx
  apply (norm_sub_le_norm_sub_add_norm_sub _ (↑(t*v * mass φ x) : ℂ) _).trans
  apply add_le_add
  · have he : corr a b x - ↑(t*v * mass φ x) = ∑ p ∈ primesTo x, δ p := by
      rw [corr, mass, mul_sum, Complex.ofReal_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p hp => (ite_eq_left (mem_primesTo.mp hp).1).symm
    rw [he]
    exact (norm_sum_le _ _).trans (hd.norm.sum_le_tsum _ fun _ _ => norm_nonneg _)
  · rw [← Complex.ofReal_sub, ← mul_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem PairAsymptotic.diagonal {φ : ℝ → ℝ} {a : Coeff} (ha : PairAsymptotic a a 1 φ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |diag a x - φ x| ≤ C := by
  obtain ⟨C,hC⟩ := ha
  refine ⟨C, ?_⟩
  filter_upwards [hC] with x hx
  rwa [one_mul, corr_self, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hx

end Selberg
