module

public import SelbergOrthogonality.Continuation
public import SelbergOrthogonality.GaussianTest
public import SelbergOrthogonality.DiscreteBound

@[expose] public section

/-! # Realizing prescribed prime coefficients by entire Selberg functions -/

noncomputable section
open Real Filter
open scoped ComplexConjugate
namespace Selberg

variable {d : Mode} {Y : ℝ} {v : ℕ → ℝ} {w : Space → ℝ}

theorem Mode.cap_bound (d : Mode) {p : ℕ} (hp : exp 1 ≤ (p:ℝ)) :
    d.cap p ≤ log p ^ 20 := by
  have hl := (le_log_iff_exp_le ((exp_pos 1).trans_le hp)).mpr hp
  unfold cap
  split
  · split <;> first | exact le_rfl | positivity
  · exact (ordinary_le_one hp).trans (one_le_pow₀ hl)

theorem Prescription.cap (hv : Prescription d v) (hw : Within (d.allowance Y) w)
    {p : ℕ} (hp : p.Prime) : |localValue Y v w p| ≤ d.cap p * (p:ℝ)^(-d.σ) := by
  apply (hv.bound hw hp).trans
  unfold Mode.b
  split
  · exact le_of_eq (by ring)
  · rw [zero_mul,zero_div]
    exact mul_nonneg (d.cap_nonneg p) (by positivity)

theorem Prescription.cap' (hv : Prescription d v) (hw : Within (d.allowance Y) w)
    {p : ℕ} (hp : p.Prime) : |localValue Y v w p| ≤ d.cap p :=
  (hv.cap hw hp).trans (mul_le_of_le_one_right (d.cap_nonneg p)
    (rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hp.one_le) (neg_nonpos.mpr d.σ_nonneg)))

theorem Prescription.ramanujan (hv : Prescription d v) (hw : Within (d.allowance Y) w) :
    Ramanujan (coefficients (localValue Y v w)) := by
  apply ramanujan_extend
  intro ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1)),
    tendsto_natCast_atTop_atTop.eventually (log_rpow_small 20 hε zero_lt_one)] with p hp hl h
  rw [Complex.norm_real,Real.norm_eq_abs]
  rw [one_mul] at hl
  exact (hv.cap' hw h).trans ((d.cap_bound hp).trans hl)

theorem Prescription.absSum (hv : Prescription d v) (hw : Within (d.allowance Y) w)
    (hY : exp 2 ≤ Y) :
    Summable fun n : ℕ => ‖coefficients (localValue Y v w) n‖ / (n:ℝ) := by
  apply U_summable.of_nonneg_of_le (fun n => by positivity)
  intro n
  rw [coefficients,norm_extend]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply le_trans _ (d.B_le_U hY n)
  apply extend_mono (fun _ => norm_nonneg _)
  intro p hp
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold Mode.b
  split
  · exact (hv.cap' hw hp).trans (by linarith [d.cap_nonneg p])
  next h => simp [localValue,h]

/-- The same gamma factor and the same scale work for the whole family. -/
structure Constructed (d : Mode) {q : ℝ} (hq : 0 < q) (a : Coeff) : Prop where
  member : Member a
  entire : Continuation a (arch d.k_pos hq) 0 (continuation a d.k q)
  real : ∀ n, conj (a n) = a n
  linear : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 2 ≤ j → a (p^j) = 0
  absSum : Summable fun n : ℕ => ‖a n‖ / (n:ℝ)

/-- The analytic conclusion for a given scale and fixed point. -/
theorem Sampler.construct_fixed {q : ℝ} (A : Sampler d Y)
    (hY : exp 2 ≤ Y) (hx : ∀ p : ℕ, Y ≤ (p:ℝ) → log p ^ 20 ≤ (p:ℝ)^((1:ℝ)/4))
    (hq : 0 < q) (hc : ∀ u, A.ColumnBound q u) (hv : Prescription d v)
    (hw : Within (d.allowance Y) w) (he : A.response q (seed Y v w) = w) :
    Constructed d hq (coefficients (localValue Y v w)) := by
  have hr := hv.ramanujan hw
  have hs := A.symmetry hq hc hv hw he hr
  have hz (n : ℕ) : conj (coefficients (localValue Y v w) n) = coefficients (localValue Y v w) n :=
    by rw [coefficients_eq,Complex.conj_ofReal]
  have hc' := theta_continuation hr hz d.k_pos hq hs
  refine ⟨⟨extend_mult _,hr,?_,_,_,_,hc'⟩,hc',hz,
    fun _ hp _ hj => extend_prime_power _ hp hj,hv.absSum hw hY⟩
  apply euler_extend (by norm_num : (1:ℝ)/4 < 1/2)
  intro p hp
  rw [Complex.norm_real,Real.norm_eq_abs]
  by_cases hy : Y ≤ (p:ℝ)
  · have hl := hx p hy
    exact (hv.cap' hw hp).trans ((d.cap_bound
      ((Real.exp_le_exp.mpr (by norm_num : (1:ℝ) ≤ 2)).trans (hY.trans hy))).trans hl)
  · rw [localValue,ite_eq_right hy,abs_zero]; positivity

theorem PrimeError.construct (h : PrimeError) (d : Mode) :
    ∀ᶠ Y : ℝ in atTop, ∃ (q : ℝ) (hq : 0 < q), ∀ v : ℕ → ℝ, Prescription d v →
      ∃ w, Within (d.allowance Y) w ∧ Constructed d hq (coefficients (localValue Y v w)) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (log_rpow_small 20
    (show (0:ℝ) < 1/4 by norm_num) zero_lt_one)
  filter_upwards [h.operator_exists d,eventually_ge_atTop (exp 2),eventually_ge_atTop X]
    with Y ho hY hYX
  obtain ⟨A,q,hq,hc⟩ := ho
  refine ⟨q,hq,?_⟩
  intro v hv
  obtain ⟨w,hw,he⟩ := A.fixed hc hv
  refine ⟨w,hw,A.construct_fixed hY ?_ hq hc hv hw he⟩
  intro p hp
  simpa only [one_mul] using hX p (hYX.trans hp)

end Selberg
