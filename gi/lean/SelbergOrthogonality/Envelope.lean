module

public import SelbergOrthogonality.Moment
public import SelbergOrthogonality.Squarefree

@[expose] public section

/-! # Nonnegative majorants for the two constructions -/

noncomputable section
open Real Filter Finset
namespace Selberg

inductive Mode
  | large
  | small
  deriving DecidableEq

namespace Mode
def k : Mode → ℝ
  | large => 101 / 2
  | small => 25 / 2

def order : Mode → ℕ
  | large => 40
  | small => 1

/-- Relative width of the interpolation intervals is x^(-δ). -/
def δ : Mode → ℝ
  | large => 1 / 32
  | small => 7 / 50

/-- Extra decay required of the coefficients. -/
def σ : Mode → ℝ
  | large => 0
  | small => 43 / 100

/-- Decay of the continuous part of the correction. -/
def β : Mode → ℝ
  | large => 2 / 101
  | small => 11 / 25

def cutoff : Mode → ℝ
  | large => 1 / 8
  | small => 1 / 2

def width (d : Mode) (x : ℝ) := x ^ (1 - d.δ)

variable (d : Mode)
theorem k_pos : 0 < d.k := by cases d <;> norm_num [k]
theorem order_pos : 0 < d.order := by cases d <;> norm_num [order]
theorem δ_pos : 0 < d.δ := by cases d <;> norm_num [δ]
theorem δ_lt : d.δ < 1 := by cases d <;> norm_num [δ]
theorem σ_nonneg : 0 ≤ d.σ := by cases d <;> norm_num [σ]
theorem σ_lt_β : d.σ < d.β := by cases d <;> norm_num [σ,β]
theorem β_pos : 0 < d.β := d.σ_nonneg.trans_lt d.σ_lt_β
theorem β_lt : d.β < 1/2 := by cases d <;> norm_num [β]
theorem decay : 1 ≤ d.σ + d.β + d.δ * d.order := by cases d <;> norm_num [σ,β,δ,order]
theorem cutoff_pos : 0 < d.cutoff := by cases d <;> norm_num [cutoff]
theorem short : d.δ < (3/10)*d.cutoff := by cases d <;> norm_num [δ,cutoff]

theorem width_pos {x : ℝ} (hx : 0 < x) : 0 < d.width x := rpow_pos_of_pos hx _
theorem width_ge {x : ℝ} (hx : 1 ≤ x) : 1 ≤ d.width x :=
  Real.one_le_rpow hx (sub_nonneg.mpr d.δ_lt.le)
theorem width_mono {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : d.width x ≤ d.width y :=
  rpow_le_rpow hx hy (sub_nonneg.mpr d.δ_lt.le)
theorem width_eq {x : ℝ} (hx : 0 < x) : d.width x = x / x ^ d.δ := by
  rw [width, rpow_sub hx, rpow_one]

theorem width_small {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, C * d.width x ≤ ε * x := by
  filter_upwards [(tendsto_rpow_atTop d.δ_pos).eventually_ge_atTop (C/ε),
    eventually_gt_atTop 0] with x he hx
  rw [d.width_eq hx, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hε] at he
  linarith only [mul_le_mul_of_nonneg_right he hx.le]

/-- Half the envelope at p, before the additional power saving in degree 25. -/
def cap (p : ℕ) : ℝ :=
  if chosen p then (if d = large then log p ^ 20 else 0) else ordinary p

def b (Y : ℝ) (p : ℕ) : ℝ := if Y ≤ (p:ℝ) then 2 * d.cap p else 0

def B (Y : ℝ) (n : ℕ) := extend (d.b Y) n

def u (Y : ℝ) (n : ℕ) := if n.Prime ∧ ¬ chosen n then 0 else d.B Y n

theorem cap_nonneg (p : ℕ) : 0 ≤ d.cap p := by
  unfold cap
  split
  · split <;> positivity
  · exact ordinary_nonneg _

theorem b_nonneg (Y : ℝ) (p : ℕ) : 0 ≤ d.b Y p := by
  unfold b
  split
  · exact mul_nonneg zero_le_two (d.cap_nonneg _)
  · exact le_rfl

theorem B_nonneg (Y : ℝ) (n : ℕ) : 0 ≤ d.B Y n := extend_nonneg (d.b_nonneg Y) n

theorem u_nonneg (Y : ℝ) (n : ℕ) : 0 ≤ d.u Y n := by
  unfold u
  split
  · exact le_rfl
  · exact d.B_nonneg _ _

theorem u_le_B (Y : ℝ) (n : ℕ) : d.u Y n ≤ d.B Y n := by
  unfold u
  split
  · exact d.B_nonneg _ _
  · exact le_rfl

theorem B_support {n : ℕ} {Y : ℝ} (hn : 0 < d.B Y n) :
    Squarefree n ∧ ∀ p ∈ n.primeFactors, Y ≤ (p:ℝ) := by
  unfold B at hn
  have hs : Squarefree n := by
    by_contra h
    rw [extend_zero _ h] at hn
    exact lt_irrefl _ hn
  refine ⟨hs, fun p hp => ?_⟩
  by_contra h
  rw [extend_eq _ hs, prod_eq_zero hp (show d.b Y p = 0 from ite_eq_right h)] at hn
  exact lt_irrefl _ hn

theorem B_min {n : ℕ} {Y : ℝ} (hn : 0 < d.B Y n) (h : n ≠ 1) : Y ≤ (n:ℝ) := by
  obtain ⟨hs,hp⟩ := d.B_support hn
  obtain ⟨p,hpr,hpn⟩ := Nat.exists_prime_and_dvd h
  exact (hp p (Nat.mem_primeFactors.mpr ⟨hpr,hpn,hs.ne_zero⟩)).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd hs.ne_zero.bot_lt hpn))

end Mode

/-- This one summable sequence controls both rough and smooth integers. -/
def major (p : ℕ) : ℝ :=
  8 * ((log p ^ 2)⁻¹ + if chosen p then log p ^ 35 else 0)

def U (n : ℕ) : ℝ := extend major n

theorem major_nonneg (p : ℕ) : 0 ≤ major p := by
  have := log_natCast_nonneg p
  unfold major
  split <;> positivity

theorem U_nonneg (n : ℕ) : 0 ≤ U n := extend_nonneg major_nonneg n

theorem U_summable : Summable fun n : ℕ => U n / n := by
  apply extend_div_summable major_nonneg
  simp only [major, mul_div_assoc, add_div]
  exact ((log_series 2 (by decide)).add chosen_moment).mul_left _

theorem Mode.b_le_major (d : Mode) {Y : ℝ} (hY : exp 2 ≤ Y) (p : ℕ) :
    d.b Y p ≤ major p := by
  unfold Mode.b
  split
  next hp =>
    have hl := (le_log_iff_exp_le ((exp_pos 2).trans_le (hY.trans hp))).mpr (hY.trans hp)
    have h₁ : 1 ≤ log p := by linarith
    have h₀ : 0 < log p := by linarith
    unfold Mode.cap major
    by_cases h : chosen p
    · rw [ite_eq_left h,ite_eq_left h]
      split
      · have he := pow_le_pow_right₀ h₁ (show 20 ≤ (35:ℕ) by decide)
        linarith [show 0 ≤ (log p ^ 2)⁻¹ by positivity, show 0 ≤ log p^20 by positivity]
      · rw [mul_zero]; positivity
    · rw [ite_eq_right h,ite_eq_right h,add_zero,ordinary]
      have he := inv_anti₀ (show 0 < log p ^ 2 by positivity)
        (pow_le_pow_right₀ h₁ (show 2 ≤ (3:ℕ) by decide))
      linarith [show 0 ≤ (log p ^ 3)⁻¹ by positivity]
  next => exact major_nonneg p

theorem Mode.B_le_U (d : Mode) {Y : ℝ} (hY : exp 2 ≤ Y) (n : ℕ) :
    d.B Y n ≤ U n :=
  extend_mono (d.b_nonneg _) (fun p _ => d.b_le_major hY p) n

theorem Mode.b_cube (d : Mode) {p : ℕ} {Y : ℝ} (hY : exp 2 ≤ Y) (hp : Y ≤ (p:ℝ)) :
    d.b Y p ^ 3 * log p ^ 4 ≤ major p ^ 2 := by
  have hl := (le_log_iff_exp_le ((exp_pos 2).trans_le (hY.trans hp))).mpr (hY.trans hp)
  have h₁ : 1 ≤ log p := by linarith
  have h₀ : 0 < log p := by linarith
  rw [Mode.b, ite_eq_left hp, Mode.cap,major]
  by_cases h : chosen p
  · rw [ite_eq_left h,ite_eq_left h]
    split
    · calc
        _ = 8 * log p ^ 64 := by ring
        _ ≤ 64 * log p ^ 70 := by gcongr <;> norm_num
        _ = (8 * log p ^ 35)^2 := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)
    · simp only [mul_zero,zero_pow (by decide : 3 ≠ 0),zero_mul]; positivity
  · rw [ite_eq_right h,ite_eq_right h,add_zero,ordinary]
    field_simp
    linarith

theorem b_square {p : ℕ} {Y : ℝ} (hY : exp 2 ≤ Y) (hp : Y ≤ (p:ℝ)) :
    Mode.small.b Y p ^ 2 * log p ^ 4 ≤ major p := by
  have hl := (le_log_iff_exp_le ((exp_pos 2).trans_le (hY.trans hp))).mpr (hY.trans hp)
  have h₀ : 0 < log p := by linarith
  rw [Mode.b, ite_eq_left hp, Mode.cap,major]
  by_cases h : chosen p
  · simp only [ite_eq_left h, show Mode.small ≠ Mode.large by decide,
      ↓reduceIte, mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  · rw [ite_eq_right h,ite_eq_right h,add_zero,ordinary]
    field_simp
    norm_num

private theorem sum_le_product (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ s, 2 ≤ w p) :
    ∑ p ∈ s, w p ≤ ∏ p ∈ s, w p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h := hw i (mem_insert_self ..)
    have hs : ∀ p ∈ s, 2 ≤ w p := fun p hp => hw p (mem_insert_of_mem hp)
    by_cases he : s = ∅
    · simp [he]
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr he
    have h₂ : 2 ≤ ∑ p ∈ s, w p := (hs j hj).trans
      (single_le_sum (fun p hp => by linarith [hs p hp]) hj)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih hs) (by linarith))
    linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₂)]

theorem Mode.B_power (d : Mode) {Y : ℝ} (hY : exp 2 ≤ Y)
    {n : ℕ} (hn : 0 < d.B Y n) {a b : ℕ}
    (hp : ∀ p : ℕ, Y ≤ (p:ℝ) → d.b Y p ^ a * log p ^ 4 ≤ major p ^ b) :
    d.B Y n ^ a * log n ^ 4 ≤ U n ^ b := by
  obtain ⟨hs,hp'⟩ := d.B_support hn
  have hl : log n ≤ ∏ p ∈ n.primeFactors, log p := by
    have he : ∏ p ∈ n.primeFactors, (p:ℝ) = n := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]
    have hc := log_prod (s := n.primeFactors) (f := fun p : ℕ => (p:ℝ))
      (fun p h => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)
    rw [he] at hc
    rw [hc]
    apply sum_le_product
    intro p h
    exact (le_log_iff_exp_le ((exp_pos 2).trans_le (hY.trans (hp' p h)))).mpr
      (hY.trans (hp' p h))
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (log_natCast_nonneg _) hl 4) (pow_nonneg hn.le _))
  rw [Mode.B, U, extend_eq _ hs,extend_eq _ hs, ← prod_pow, ← prod_pow, ← prod_pow,
    ← prod_mul_distrib]
  exact prod_le_prod₀ (fun p _ => mul_nonneg (pow_nonneg (d.b_nonneg _ _) _) (by positivity))
    (fun p h => hp p (hp' p h))

theorem Mode.B_cube (d : Mode) {Y : ℝ} (hY : exp 2 ≤ Y)
    {n : ℕ} (hn : 0 < d.B Y n) : d.B Y n ^ 3 * log n ^ 4 ≤ U n ^ 2 :=
  d.B_power hY hn (fun _ hp => d.b_cube hY hp)

theorem B_square {Y : ℝ} (hY : exp 2 ≤ Y)
    {n : ℕ} (hn : 0 < Mode.small.B Y n) : Mode.small.B Y n ^ 2 * log n ^ 4 ≤ U n := by
  simpa using Mode.small.B_power (b := 1) (a := 2) hY hn (fun _ hp => by
    rw [pow_one]; exact b_square hY hp)

theorem Mode.B_mul (d : Mode) (Y : ℝ) {a b : ℕ} (h : Squarefree (a*b)) :
    d.B Y (a*b) = d.B Y a * d.B Y b :=
  (extend_mult _).map_mul_of_coprime (Nat.coprime_of_squarefree_mul h)

theorem U_mul {a b : ℕ} (h : Squarefree (a*b)) : U (a*b) = U a * U b :=
  (extend_mult _).map_mul_of_coprime (Nat.coprime_of_squarefree_mul h)

theorem tail_small {f : ℕ → ℝ} (hf : Summable f) (hf' : ∀ n, 0 ≤ f n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Finset ℕ, (∀ n ∈ s, Y ≤ (n:ℝ)) → ∑ n ∈ s, f n ≤ ε := by
  obtain ⟨N,hN⟩ := (hf.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show (∑' i, f i) - ε < ∑' i, f i by linarith))).exists
  filter_upwards [eventually_ge_atTop (N:ℝ)] with Y hY s hs
  have hd : Disjoint (range N) s := disjoint_right.mpr fun n hn h =>
    (not_lt_of_ge (Nat.cast_le.mp (hY.trans (hs n hn)))) (mem_range.mp h)
  have h := hf.sum_le_tsum (range N ∪ s) (fun n _ => hf' n)
  rw [sum_union hd] at h
  change (∑' i, f i) - ε < ∑ i ∈ range N, f i at hN
  linarith

theorem U_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Finset ℕ, (∀ n ∈ s, Y ≤ (n:ℝ)) → ∑ n ∈ s, U n / n ≤ ε :=
  tail_small U_summable (fun n => div_nonneg (U_nonneg n) (by positivity)) hε

end Selberg
