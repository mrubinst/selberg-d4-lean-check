import SelbergFPRS.Params
import SelbergOrthogonality.Bessel
import SelbergFPRS.Bessel.Sonine

/-!
# The Fourier transform of a sphere in `ℝ⁴` (Lemma 2.1, (2.7))

Module **Bessel**. `Jb v = Selberg.J 2 ((v/2)^2)` in Gu–Iskander's normalization
`J k u = ∑ (-u)^m / (m! Γ(k+m))`. Then `J' = -(v/2) J 3`, `J'' = (v/2)² J 4 - J 3 / 2`
(from `Selberg.J_deriv`); the sharp decay `|J k u| ≪ u^{-(2k-1)/4}` (`Bessel/Sonine.lean`,
copied from the degree-10 project) for `k = 2, 3, 4` gives Lemma 2.1; `|J| ≤ 1` is
Gu–Iskander's energy bound `J 2 u ² + u J 3 u ² ≤ Γ(2)⁻² = 1`; the Gaussian identity (2.7)
comes from termwise integration of the power series, as in (2.8).
-/

noncomputable section
open Real Filter MeasureTheory Set

namespace SF

/-! ## `Jb` in Gu–Iskander's normalization, derivatives -/

/-- (2.5): `J(v) = J(2, (v/2)²)`. -/
lemma Jb_eq (v : ℝ) : Jb v = Selberg.J 2 ((v / 2) ^ 2) := by
  rw [Jb, Selberg.J]
  refine tsum_congr fun m => ?_
  have hg : Gamma (2 + (m : ℝ)) = ((m + 1).factorial : ℝ) := by
    rw [show (2 : ℝ) + m = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [Selberg.jt, hg, neg_pow ((v / 2) ^ 2), ← pow_mul]

lemma Jb_fun : Jb = fun v => Selberg.J 2 ((v / 2) ^ 2) := funext Jb_eq

lemma hasDerivAt_half_sq (v : ℝ) : HasDerivAt (fun x : ℝ => (x / 2) ^ 2) (v / 2) v := by
  have := ((hasDerivAt_id' v).div_const 2).fun_pow 2
  refine this.congr_deriv ?_
  ring

lemma Jb_hasDerivAt (v : ℝ) :
    HasDerivAt Jb (-Selberg.J 3 ((v / 2) ^ 2) * (v / 2)) v := by
  have hJ := Selberg.J_deriv (k := 2) (by norm_num) ((v / 2) ^ 2)
  rw [show (2 : ℝ) + 1 = 3 by norm_num] at hJ
  rw [Jb_fun]
  exact hJ.comp v (hasDerivAt_half_sq v)

lemma deriv_Jb : deriv Jb = fun v => -Selberg.J 3 ((v / 2) ^ 2) * (v / 2) :=
  funext fun v => (Jb_hasDerivAt v).deriv

lemma Jb'_hasDerivAt (v : ℝ) :
    HasDerivAt (fun x => -Selberg.J 3 ((x / 2) ^ 2) * (x / 2))
      (Selberg.J 4 ((v / 2) ^ 2) * (v / 2) ^ 2 - Selberg.J 3 ((v / 2) ^ 2) / 2) v := by
  have hJ := Selberg.J_deriv (k := 3) (by norm_num) ((v / 2) ^ 2)
  rw [show (3 : ℝ) + 1 = 4 by norm_num] at hJ
  have h := ((hJ.comp v (hasDerivAt_half_sq v)).neg).mul ((hasDerivAt_id' v).div_const 2)
  refine h.congr_deriv ?_
  simp only [Function.comp, Pi.neg_apply]
  ring

lemma deriv_deriv_Jb : deriv (deriv Jb) =
    fun v => Selberg.J 4 ((v / 2) ^ 2) * (v / 2) ^ 2 - Selberg.J 3 ((v / 2) ^ 2) / 2 := by
  rw [deriv_Jb]
  exact funext fun v => (Jb'_hasDerivAt v).deriv

theorem Jb_contDiff : ContDiff ℝ 2 Jb := by
  rw [Jb_fun]
  have h : ContDiff ℝ ((2 : ℕ) : WithTop ℕ∞) (Selberg.J 2) := Selberg.J_smooth (by norm_num) 2
  exact h.comp (by fun_prop)

lemma Jb_continuous : Continuous Jb := Jb_contDiff.continuous

/-! ## Values: `J(0) = 1`, `|J| ≤ 1` -/

/-- `J(0) = 1` and `|J| ≤ 1`. -/
theorem Jb_zero : Jb 0 = 1 := by
  rw [Jb_eq, show ((0 : ℝ) / 2) ^ 2 = 0 by norm_num, Selberg.J_zero (by norm_num),
    Real.Gamma_two, div_one]

theorem Jb_abs_le_one : ∀ v : ℝ, |Jb v| ≤ 1 := by
  intro v
  have hu : 0 ≤ (v / 2) ^ 2 := sq_nonneg _
  have hE := Selberg.energy_bound (k := 2) (by norm_num) hu
  rw [Selberg.energy, Real.Gamma_two, div_one, one_pow] at hE
  have h1 : Selberg.J 2 ((v / 2) ^ 2) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hu (sq_nonneg (Selberg.J (2 + 1) ((v / 2) ^ 2)))]
  rw [Jb_eq]
  have := sq_abs (Selberg.J 2 ((v / 2) ^ 2))
  nlinarith [abs_nonneg (Selberg.J 2 ((v / 2) ^ 2))]

/-! ## Lemma 2.1: decay -/

lemma sq_rpow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num

/-- Sharp decay of `J(k, w²)` for `k = 2, 3, 4` and `w ≥ 2`: `≤ C w^{-(2k-1)/2}`. -/
lemma Jk_sharp (k : ℕ) (hk2 : 2 ≤ k) (hk4 : k ≤ 4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 2 ≤ w →
    |Selberg.J k (w ^ 2)| ≤ C * w ^ (-((2 * (k : ℝ) - 1) / 2)) := by
  have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hk4' : (k : ℝ) ≤ 4 := by exact_mod_cast hk4
  obtain ⟨C, hC, h⟩ := BesselAux.J_sharp (k := k) (by linarith)
  refine ⟨C, hC, fun w hw => ?_⟩
  have hw0 : 0 ≤ w := by linarith
  have hu : BesselAux.mk k + 1 ≤ w ^ 2 := by
    unfold BesselAux.mk; nlinarith
  have := h _ hu
  rwa [sq_rpow hw0, BesselAux.sk, show 2 * -((2 * (k : ℝ) - 1) / 4) = -((2 * (k : ℝ) - 1) / 2) by
    ring] at this

/-- The decay for `v ≥ 4`, in terms of `w = v/2`. -/
lemma Jb_decay_large : ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 4 ≤ v →
    |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v| ≤ K * (v / 2) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨A, hA, hA'⟩ := Jk_sharp 2 le_rfl (by norm_num)
  obtain ⟨B, hB, hB'⟩ := Jk_sharp 3 (by norm_num) (by norm_num)
  obtain ⟨C, hC, hC'⟩ := Jk_sharp 4 (by norm_num) (by norm_num)
  refine ⟨A + B + C + B / 2, by positivity, fun v hv => ?_⟩
  set w := v / 2 with hw
  have hw2 : 2 ≤ w := by rw [hw]; linarith
  have hw0 : 0 < w := by linarith
  have e2 : -((2 * ((2 : ℕ) : ℝ) - 1) / 2) = -(3 / 2 : ℝ) := by norm_num
  have e3 : -((2 * ((3 : ℕ) : ℝ) - 1) / 2) = -(5 / 2 : ℝ) := by norm_num
  have e4 : -((2 * ((4 : ℕ) : ℝ) - 1) / 2) = -(7 / 2 : ℝ) := by norm_num
  have hA2 := hA' w hw2
  have hB2 := hB' w hw2
  have hC2 := hC' w hw2
  rw [e2] at hA2
  rw [e3] at hB2
  rw [e4] at hC2
  push_cast at hA2 hB2 hC2
  have p53 : w ^ (-(5 / 2 : ℝ)) * w = w ^ (-(3 / 2 : ℝ)) := by
    rw [← rpow_add_one hw0.ne']; norm_num
  have p75 : w ^ (-(7 / 2 : ℝ)) * w = w ^ (-(5 / 2 : ℝ)) := by
    rw [← rpow_add_one hw0.ne']; norm_num
  have p73 : w ^ (-(7 / 2 : ℝ)) * w ^ 2 = w ^ (-(3 / 2 : ℝ)) := by
    rw [sq, ← mul_assoc, p75, p53]
  have p53' : w ^ (-(5 / 2 : ℝ)) ≤ w ^ (-(3 / 2 : ℝ)) :=
    rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1 : |Jb v| ≤ A * w ^ (-(3 / 2 : ℝ)) := by rw [Jb_eq]; exact hA2
  have h2 : |deriv Jb v| ≤ B * w ^ (-(3 / 2 : ℝ)) := by
    rw [deriv_Jb]
    simp only
    rw [← hw, abs_mul, abs_neg, abs_of_pos hw0, ← p53, ← mul_assoc]
    gcongr
  have h3 : |deriv (deriv Jb) v| ≤ C * w ^ (-(3 / 2 : ℝ)) + B / 2 * w ^ (-(3 / 2 : ℝ)) := by
    rw [deriv_deriv_Jb]
    simp only
    rw [← hw]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (by positivity : 0 < w ^ 2), ← p73, ← mul_assoc]
      gcongr
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |Selberg.J 3 (w ^ 2)| / 2 ≤ B * w ^ (-(5 / 2 : ℝ)) / 2 := by gcongr
        _ ≤ B * w ^ (-(3 / 2 : ℝ)) / 2 := by gcongr
        _ = B / 2 * w ^ (-(3 / 2 : ℝ)) := by ring
  calc |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v|
      ≤ A * w ^ (-(3 / 2 : ℝ)) + B * w ^ (-(3 / 2 : ℝ)) +
        (C * w ^ (-(3 / 2 : ℝ)) + B / 2 * w ^ (-(3 / 2 : ℝ))) := add_le_add (add_le_add h1 h2) h3
    _ = (A + B + C + B / 2) * w ^ (-(3 / 2 : ℝ)) := by ring

lemma continuous_decay_fun :
    Continuous fun v => |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v| := by
  rw [deriv_deriv_Jb, deriv_Jb]
  have h3 : Continuous (Selberg.J 3) := (Selberg.J_differentiable (by norm_num)).continuous
  have h4 : Continuous (Selberg.J 4) := (Selberg.J_differentiable (by norm_num)).continuous
  have h0 := Jb_continuous
  fun_prop

/-- Lemma 2.1: `|J| + |J'| + |J''| ≤ C (1 + v)^{-3/2}` for `v ≥ 0`. -/
theorem Jb_decay : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 ≤ v →
    |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v| ≤ C * (1 + v) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨K, hK, hK'⟩ := Jb_decay_large
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    continuous_decay_fun.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by norm_num))
  set z : ℝ := -(3 / 2 : ℝ) with hz
  have h5z : 0 < (5 : ℝ) ^ z := by positivity
  have h3z : 0 < (3 : ℝ) ^ z := by positivity
  refine ⟨M / 5 ^ z + K / 3 ^ z + 1, by positivity, fun v hv => ?_⟩
  have h1v : 0 < (1 + v) ^ z := by positivity
  rcases le_or_gt v 4 with hv4 | hv4
  · have hb : |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v| ≤ M := by
      have := hM v ⟨hv, hv4⟩
      rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    have h2 : (5 : ℝ) ^ z ≤ (1 + v) ^ z := rpow_le_rpow_of_nonpos (by linarith) (by linarith)
      (by norm_num [hz])
    calc |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v| ≤ M := hb
      _ = M / 5 ^ z * 5 ^ z := by field_simp
      _ ≤ M / 5 ^ z * (1 + v) ^ z := by gcongr
      _ ≤ (M / 5 ^ z + K / 3 ^ z + 1) * (1 + v) ^ z := by
          gcongr; linarith [show 0 ≤ K / 3 ^ z by positivity]
  · have h2 : (v / 2) ^ z ≤ ((1 + v) / 3) ^ z := rpow_le_rpow_of_nonpos (by linarith)
      (by linarith) (by norm_num [hz])
    rw [div_rpow (by linarith : (0 : ℝ) ≤ 1 + v) (by norm_num : (0 : ℝ) ≤ 3)] at h2
    calc |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v| ≤ K * (v / 2) ^ z := hK' v hv4.le
      _ ≤ K * ((1 + v) ^ z / 3 ^ z) := by gcongr
      _ = K / 3 ^ z * (1 + v) ^ z := by ring
      _ ≤ (M / 5 ^ z + K / 3 ^ z + 1) * (1 + v) ^ z := by
          gcongr; linarith [show 0 ≤ M / 5 ^ z by positivity]

/-! ## (2.7)–(2.8): the Gaussian identity, by termwise integration -/

/-- The gamma integral after `s = ρ²`: `∫_0^∞ s^{j/2} e^{-b √s} ds = 2 (j+1)! / b^{j+2}`. -/
lemma moment {b : ℝ} (hb : 0 < b) (j : ℕ) :
    ∫ s in Ioi (0 : ℝ), s ^ ((j : ℝ) / 2) * exp (-b * s ^ ((1 : ℝ) / 2)) =
      2 * ((j + 1).factorial : ℝ) / b ^ (j + 2) := by
  rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num)
    (by have := Nat.cast_nonneg (α := ℝ) j; linarith) hb]
  have e1 : ((j : ℝ) / 2 + 1) / (1 / 2) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have e2 : -((j : ℝ) / 2 + 1) / (1 / 2) = -((j + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [e1, e2, Real.Gamma_nat_eq_factorial, rpow_neg hb.le, rpow_natCast]
  ring

lemma moment_nonneg (b : ℝ) (j : ℕ) :
    0 ≤ ∫ s in Ioi (0 : ℝ), s ^ ((j : ℝ) / 2) * exp (-b * s ^ ((1 : ℝ) / 2)) := by
  refine setIntegral_nonneg measurableSet_Ioi fun s hs => ?_
  have : 0 ≤ s := le_of_lt hs
  positivity

/-- `((a s)^{1/4})^{2j} = (√a)^j s^{j/2}`. -/
lemma pow_term {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (j : ℕ) :
    ((a * s) ^ ((1 : ℝ) / 4)) ^ (2 * j) = (√a) ^ j * s ^ ((j : ℝ) / 2) := by
  rw [← rpow_natCast, ← rpow_mul (mul_nonneg ha hs), mul_rpow ha hs, sqrt_eq_rpow,
    ← rpow_natCast, ← rpow_mul ha]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- The `j`-th coefficient. -/
def gc (a : ℝ) (j : ℕ) : ℝ :=
  (-1) ^ j * π ^ (2 * j) * (√a) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

/-- The `j`-th term of the integrand of (2.7). -/
def gF (a t : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  gc a j * (s ^ ((j : ℝ) / 2) * exp (-(π * t) * s ^ ((1 : ℝ) / 2)))

/-- The `j`-th term of the value: `(2/π²) t^{-2} (-π√a/t)^j / j!`. -/
def gT (a t : ℝ) (j : ℕ) : ℝ :=
  (2 / π ^ 2 * t ^ (-(2 : ℝ))) * ((-(π * √a / t)) ^ j / (j.factorial : ℝ))

lemma gauss_term (a : ℝ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    gc a j * ∫ s in Ioi (0 : ℝ), s ^ ((j : ℝ) / 2) * exp (-(π * t) * s ^ ((1 : ℝ) / 2)) =
      gT a t j := by
  have hb : 0 < π * t := mul_pos pi_pos ht
  rw [moment hb, gc, gT, neg_pow (π * √a / t), div_pow, mul_pow, mul_pow, rpow_neg ht.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hf1 : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have hf2 : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
  have hpi : 0 < π := pi_pos
  field_simp
  ring

lemma exp_tsum (x : ℝ) : exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- (2.7) after the substitution `s = ρ⁴` (so `2π² ρ³ dρ = (π²/2) ds`) and `a = r⁴`:
`(π²/2) ∫_0^∞ e^{-π t √s} J(2π (a s)^{1/4}) ds = t^{-2} e^{-π √a / t}`. -/
theorem gauss_pair : ∀ t a : ℝ, 0 < t → 0 ≤ a →
    IntegrableOn (fun s : ℝ => Real.exp (-π * t * Real.sqrt s) * Jb (2 * π * (a * s) ^ ((1 : ℝ) / 4)))
      (Set.Ioi 0) ∧
    (π ^ 2 / 2) * ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-π * t * Real.sqrt s) * Jb (2 * π * (a * s) ^ ((1 : ℝ) / 4)) =
      t ^ (-(2 : ℝ)) * Real.exp (-π * Real.sqrt a / t) := by
  intro t a ht ha
  have hb : 0 < π * t := mul_pos pi_pos ht
  -- integrability, from `|J| ≤ 1`
  have hint : IntegrableOn
      (fun s : ℝ => Real.exp (-π * t * Real.sqrt s) * Jb (2 * π * (a * s) ^ ((1 : ℝ) / 4)))
      (Set.Ioi 0) := by
    have hg := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := (1 : ℝ) / 2) (b := π * t)
      (by norm_num) (by norm_num) hb
    refine Integrable.mono' hg ?_ ?_
    · have hc : Continuous fun s : ℝ =>
          Real.exp (-π * t * Real.sqrt s) * Jb (2 * π * (a * s) ^ ((1 : ℝ) / 4)) := by
        have h4 : Continuous fun s : ℝ => (a * s) ^ ((1 : ℝ) / 4) :=
          (Real.continuous_rpow_const (by norm_num)).comp (continuous_const.mul continuous_id)
        have h0 := Jb_continuous
        fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _), rpow_zero, one_mul,
        ← sqrt_eq_rpow, show -(π * t) * √s = -π * t * √s by ring]
      have := Jb_abs_le_one (2 * π * (a * s) ^ ((1 : ℝ) / 4))
      have := exp_pos (-π * t * √s)
      nlinarith
  refine ⟨hint, ?_⟩
  -- termwise integration (2.8)
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      Real.exp (-π * t * Real.sqrt s) * Jb (2 * π * (a * s) ^ ((1 : ℝ) / 4)) =
        ∑' j : ℕ, gF a t j s := by
    intro s hs
    rw [Jb, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [gF, gc, show 2 * π * (a * s) ^ ((1 : ℝ) / 4) / 2 = π * (a * s) ^ ((1 : ℝ) / 4) by ring,
      mul_pow, pow_term ha (le_of_lt hs) j, sqrt_eq_rpow s,
      show -π * t * s ^ (1 / (2 : ℝ)) = -(π * t) * s ^ ((1 : ℝ) / 2) by ring]
    ring
  have hFint : ∀ j : ℕ, Integrable (gF a t j) (volume.restrict (Ioi 0)) := fun j =>
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      (by have := Nat.cast_nonneg (α := ℝ) j; linarith) (by norm_num) hb).const_mul (gc a j)
  have hval : ∀ j : ℕ, ∫ s in Ioi (0 : ℝ), gF a t j s = gT a t j := fun j => by
    simp only [gF]
    rw [integral_const_mul, gauss_term a ht]
  have hnorm : ∀ j : ℕ, ∫ s in Ioi (0 : ℝ), ‖gF a t j s‖ = |gT a t j| := fun j => by
    have : ∫ s in Ioi (0 : ℝ), ‖gF a t j s‖ = ∫ s in Ioi (0 : ℝ),
        |gc a j| * (s ^ ((j : ℝ) / 2) * exp (-(π * t) * s ^ ((1 : ℝ) / 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have : 0 ≤ s ^ ((j : ℝ) / 2) * exp (-(π * t) * s ^ ((1 : ℝ) / 2)) := by
        have : 0 ≤ s := le_of_lt hs
        positivity
      rw [gF, Real.norm_eq_abs, abs_mul, abs_of_nonneg this]
    rw [this, integral_const_mul, ← gauss_term a ht, abs_mul,
      abs_of_nonneg (moment_nonneg _ j)]
  have hsum : Summable fun j : ℕ => ∫ s in Ioi (0 : ℝ), ‖gF a t j s‖ := by
    simp_rw [hnorm]
    exact ((Real.summable_pow_div_factorial (-(π * √a / t))).mul_left
      (2 / π ^ 2 * t ^ (-(2 : ℝ)))).abs
  rw [setIntegral_congr_fun measurableSet_Ioi hpt,
    ← integral_tsum_of_summable_integral_norm hFint hsum, tsum_congr hval]
  simp only [gT]
  rw [tsum_mul_left, ← exp_tsum, show -π * √a / t = -(π * √a / t) by ring]
  have hpi : 0 < π := pi_pos
  field_simp

end SF
