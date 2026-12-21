module

public import SelbergOrthogonality.LargeScale
public import SelbergOrthogonality.GlobalLog
public import SelbergOrthogonality.EulerProduct

@[expose] public section

/-! # The independent prescriptions of Proposition 3.2 -/

noncomputable section
open Real Filter
open scoped Topology ComplexConjugate
namespace Selberg

theorem Sampler.fixed_unique {d : Mode} {Y q : ℝ} (A : Sampler d Y)
    (hc : ∀ u, A.ColumnBound q u) {v : ℕ → ℝ} (hv : Prescription d v) :
    ∃! w, Within (d.allowance Y) w ∧ A.response q (seed Y v w) = w := by
  obtain ⟨w,hw,he⟩ := A.fixed hc hv
  refine ⟨w,⟨hw,he⟩,?_⟩
  rintro w' ⟨hw',he'⟩
  have h (n : ℕ) : Close (d.allowance Y) w' w (2 * (1/2:ℝ)^n) := by
    induction n with
    | zero =>
      intro u
      apply (abs_sub _ _).trans
      rw [pow_zero,mul_one,two_mul]
      exact add_le_add (hw'.2 u) (hw.2 u)
    | succ n ih =>
      have hr : 0 ≤ 2 * (1/2:ℝ)^n := by positivity
      have hh := A.response_close hc (hv.seed_within hw') (hv.seed_within hw) hr
        (fun u => (hv.seed_bounds hw' hw hr ih u).2)
      rw [he',he] at hh
      rw [pow_succ,show 2 * ((1/2:ℝ)^n * (1/2)) = 2 * (1/2:ℝ)^n / 2 by ring]
      exact hh
  funext u
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2).mul_const (d.allowance Y u)
  rw [mul_zero,zero_mul] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto ht (.of_forall fun n => h n u)))

namespace LargeScale

/-- The entire completion agrees with the gamma product in the right half-plane. -/
def Completed (L : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ s, Λ s = Λ (1-s)) ∧
    ∀ s : ℂ, 0 < s.re → Λ s =
      ((↑(L^2 / π) : ℂ) ^ ((101/2:ℂ)*s)) * Complex.Gamma ((101/2:ℂ)*s) * g s

theorem completed {L : ℝ} (hL : 0 < L) {a : Coeff} (ha : Ramanujan a)
    (hs : ThetaSymmetry (theta a Mode.large.k (q L)) Mode.large.k) :
    Completed L (continuation a Mode.large.k (q L)) := by
  have hk := Mode.large.k_pos
  have hq := q_pos hL
  obtain ⟨hd,hr⟩ := mellin_entire_reflect hk (theta_continuous ha hk hq)
    (theta_decay ha hk hq) hs
  refine ⟨fun s => mellin (theta a Mode.large.k (q L)) (Mode.large.k*s),
    hd.comp (show Differentiable ℂ (fun s : ℂ => ↑Mode.large.k * s) by fun_prop),?_,?_⟩
  · intro s
    dsimp only
    rw [mul_sub,mul_one]
    exact (hr _).symm
  intro s hs'
  dsimp only
  rw [← completed_eq a hk hq s hs',arch_factor,
    show L^2 / π = (q L)⁻¹ by rw [q,inv_div],Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hq.le]; exact pi_pos.ne),
    Complex.cpow_neg,show (↑Mode.large.k:ℂ) = 101/2 by norm_num [Mode.k]]

/-- Prime values for the literal set S of Section 3. -/
structure Values (L : ℝ) (α : ℕ → ℝ) (a : Coeff) : Prop where
  zero : ∀ p : ℕ, p.Prime → (p:ℝ) < Y L → a p = 0
  prescribed : ∀ p : ℕ, prescribedPrime p → Y L ≤ (p:ℝ) → a p = (α p : ℂ)
  other : ∀ p : ℕ, p.Prime → ¬ prescribedPrime p → ‖a p‖ ≤ ordinary p

def input (L : ℝ) (α : ℕ → ℝ) (p : ℕ) : ℝ :=
  if prescribedPrime p ∧ Y L ≤ (p:ℝ) then α p else 0

def Admissible (L : ℝ) (α : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, prescribedPrime p → Y L ≤ (p:ℝ) → |α p| ≤ log p ^ 20

theorem Admissible.input_bound {L : ℝ} {α : ℕ → ℝ} (h : Admissible L α) :
    Prescription .large (input L α) := by
  intro p hp
  simp only [Mode.cap,ite_eq_left hp,ite_true,Mode.σ,neg_zero,rpow_zero,mul_one,input]
  split
  next h' => exact h p h'.1 h'.2
  rw [abs_zero]; positivity

theorem Admissible.values {L : ℝ} {α : ℕ → ℝ} (h : Admissible L α) {w : Space → ℝ}
    (hw : Within (Mode.large.allowance (Y L)) w) :
    Values L α (coefficients (localValue (Y L) (input L α) w)) := by
  constructor
  · intro p hp hy
    rw [coefficients,extend_prime _ hp]
    simp [localValue,hy.not_ge]
  · intro p hp hy
    rw [coefficients,extend_prime _ hp.1]
    simp [localValue,hy,prescribed_chosen hp,input,hp]
  · intro p hp hs
    rw [coefficients,extend_prime _ hp,Complex.norm_real,Real.norm_eq_abs]
    by_cases hc : chosen p
    · simpa [localValue,hc,input,hs] using ordinary_nonneg p
    simpa only [Mode.cap,ite_eq_right hc] using h.input_bound.cap' hw hp

/-- The scale and the interpolation data are independent of the prescribed values. -/
theorem prescribe (h : PrimeError) :
    ∀ᶠ L : ℝ in atTop, ∃ hq : 0 < q L, ∀ α, Admissible L α →
      ∃ a, Constructed .large hq a ∧ Values L α a ∧
        Completed L (continuation a Mode.large.k (q L)) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (log_rpow_small 20
    (show (0:ℝ) < 1/4 by norm_num) zero_lt_one)
  filter_upwards [Y_top.eventually (h.sampler .large),columns h,
    Y_top.eventually_ge_atTop (exp 2),Y_top.eventually_ge_atTop X,eventually_gt_atTop 0]
    with L ⟨A⟩ hc hY hX' hL
  have hx (p : ℕ) (hp : Y L ≤ (p:ℝ)) : log p ^ 20 ≤ (p:ℝ)^((1:ℝ)/4) := by
    simpa only [one_mul] using hX p (hX'.trans hp)
  refine ⟨q_pos hL,?_⟩
  intro α hα
  have hv := hα.input_bound
  obtain ⟨w,hw,he⟩ := (A.fixed_unique (hc A) hv).exists
  have hr := hv.ramanujan hw
  exact ⟨_, A.construct_fixed hY hx (q_pos hL) (hc A) hv hw he,hα.values hw,
    completed hL hr (A.symmetry (q_pos hL) (hc A) hv hw he hr)⟩

end LargeScale
open LargeScale in
theorem PrimeError.prescribed_primes (h : PrimeError) :
    ∀ᶠ L : ℕ in atTop, ∀ α : ℕ → ℝ, Admissible L α →
      ∃ (a : Coeff) (g : ℂ → ℂ), SelbergClass a ∧ Differentiable ℂ g ∧
        AbsoluteProduct a g 1 ∧ Completed L g ∧
        (∀ n, (a n).im = 0) ∧ (Summable fun n : ℕ => ‖a n‖ / (n:ℝ)) ∧ Values L α a := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (prescribe h)] with L ⟨_,hu⟩ α hα
  obtain ⟨a,ha,hv,hg⟩ := hu α hα
  exact ⟨a,_,(member_iff_selbergClass _).mp ha.member,ha.entire.entire,
    ha.product_one,hg,fun n => Complex.conj_eq_iff_im.mp (ha.real n),ha.absSum,hv⟩

end Selberg
