import SelbergFPRS.Euler.Mass
import SelbergOrthogonality.GlobalLog
import SelbergOrthogonality.DivisorBound

/-!
# Theorem 1.2 (i), (ii), (iv) (§9)

(S2)–(S3) come from Gu–Iskander's `theta_continuation` (with `k = 2`, `q = π/Y`, so that their
`theta a 2 q` is our `Θ` of (9.1)) and their equivalence `Member ↔ SelbergClass`
(`GlobalLog.lean`). (S4) and (S5) come from Lemma 13.1 through `EulerAux.lc_abs_le_pow` and
`EulerAux.local_log` (which use the inverse roots only through `|α| ≤ 1`, §13.4).
(iv): `∑_{p ≤ x} |a(p)|²/p ≤ ∑_p |c_p| p^{-κ} ≤ 1/4 + 1/100`, and
`a(81) = A_4(χ(3), 0) = -χ(3) = 1` (d4 used `a(16)`; now the Euler factor at `2` is `1`).

Adapted from `../lean/SelbergD10/Axioms.lean`.
-/

noncomputable section
open Real Filter

namespace SF
namespace EulerAux

open scoped ComplexConjugate

lemma toCoeff_apply (a : ℕ → ℝ) (n : ℕ) : toCoeff a n = if n = 0 then 0 else (a n : ℂ) := rfl

lemma toCoeff_of_ne (a : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : toCoeff a n = a n := by
  simp [toCoeff_apply, hn]

/-- Real coefficients. -/
lemma toCoeff_conj (a : ℕ → ℝ) (n : ℕ) : conj (toCoeff a n) = toCoeff a n := by
  rw [toCoeff_apply]
  split_ifs <;> simp

/-- `a(c)` is multiplicative. -/
lemma ec_isMultiplicative (c : ℕ → ℝ) : (toCoeff (eulerCoeff c)).IsMultiplicative := by
  refine ⟨by simp [toCoeff_apply, ec_one], fun {m n} h => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at h
    subst h
    simp [toCoeff_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_right] at h
    subst h
    simp [toCoeff_apply]
  rw [toCoeff_of_ne _ (mul_ne_zero hm hn), toCoeff_of_ne _ hm, toCoeff_of_ne _ hn, ec_mul c h]
  push_cast
  ring

/-- (S4): the Ramanujan bound `a(n) ≪_ε n^ε`. -/
lemma ec_ramanujan (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) :
    Selberg.Ramanujan (toCoeff (eulerCoeff c)) := by
  intro ε hε
  obtain ⟨C, hC, hd⟩ := Selberg.divisor_bound (ε := ε / 4) (by positivity)
  refine ⟨C ^ 4, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [toCoeff_apply, ite_eq_left rfl, norm_zero]
    positivity
  rw [toCoeff_of_ne _ hn, Complex.norm_real, Real.norm_eq_abs]
  calc |eulerCoeff c n| ≤ (n.divisors.card : ℝ) ^ 4 := ec_abs_le c hc n
    _ ≤ (C * (n : ℝ) ^ (ε / 4)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hd n) 4
    _ = C ^ 4 * (n : ℝ) ^ ε := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / 4)), ← Real.rpow_mul (Nat.cast_nonneg _),
        show ε / 4 * ((4 : ℕ) : ℝ) = ε by push_cast; ring]

/-- (S5) in Gu–Iskander's local form: `b(p^k) = k^{-1} ∑_l α_{p,l}^k`, `|b| ≤ 4`, `ϑ = 0`. -/
lemma ec_euler (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) :
    Selberg.Euler (toCoeff (eulerCoeff c)) := by
  refine ⟨0, 4, by norm_num, by norm_num, fun p hp => ?_⟩
  obtain ⟨b, hb1, hbb, hlog⟩ := local_log (eta_sign p) (hc p)
  have hpow : ∀ j, toCoeff (eulerCoeff c) (p ^ j) = localCoeff (eta p) (c p) j := fun j => by
    rw [toCoeff_of_ne _ (pow_ne_zero _ hp.ne_zero), ec_prime_pow c hp]
  refine ⟨b, ?_, fun j hj => ?_, fun z hz => ?_⟩
  · have h := hpow 1
    rw [pow_one, lc_one] at h
    rw [h, hb1]
  · rw [mul_zero, Real.rpow_zero, mul_one]
    exact hbb j hj
  · have hp1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
    have hz1 : ‖z‖ < 1 := hz.trans_le hp1
    obtain ⟨l, hl, hexp⟩ := hlog z hz1
    refine ⟨l, hl, ?_⟩
    rw [hexp]
    simp_rw [hpow]
    exact lc_hasSum (eta_sign p) (hc p) hz1

/-- Gu–Iskander's theta series with `k = 2`, `q = π / Y` is `Θ` of (9.1): `q n^{1/2} = π √(n/B)`. -/
lemma theta_eq (Y : ℕ) (a : ℕ → ℝ) (ha : a 0 = 0) (t : ℝ) :
    Selberg.theta (toCoeff a) 2 (qY Y) t = (thetaSum Y a t : ℂ) := by
  rw [thetaSum, Complex.ofReal_tsum]
  unfold Selberg.theta
  congr 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha]
  have e : -Selberg.freq 2 (qY Y) n * t = -(π / Y) * t * Real.sqrt n := by
    unfold Selberg.freq qY
    rw [Real.sqrt_eq_rpow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    ring
  rw [toCoeff_of_ne _ hn, Gt, e, Complex.ofReal_mul]

/-- The theta relation (9.1) in Gu–Iskander's form. -/
lemma theta_symmetry (Y : ℕ) (a : ℕ → ℝ) (ha : a 0 = 0)
    (hθ : ∀ t : ℝ, 0 < t → thetaSum Y a t = t ^ (-(2 : ℝ)) * thetaSum Y a (1 / t)) :
    Selberg.ThetaSymmetry (Selberg.theta (toCoeff a) 2 (qY Y)) 2 := by
  intro t ht
  rw [theta_eq Y a ha, theta_eq Y a ha, hθ t ht, ← Complex.ofReal_mul, ← mul_assoc,
    ← Real.rpow_add ht]
  norm_num

/-- Theorem 1.2 (i), (ii): Selberg class, continuation with gamma data `archY`, Euler factors. -/
theorem selberg_of_theta_aux (Y : ℕ) (hY : 0 < Y) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hθ : ∀ t : ℝ, 0 < t →
      thetaSum Y (eulerCoeff c) t = t ^ (-(2 : ℝ)) * thetaSum Y (eulerCoeff c) (1 / t)) :
    Selberg.SelbergClass (toCoeff (eulerCoeff c)) ∧
    Selberg.Continuation (toCoeff (eulerCoeff c)) (archY hY) 0 (gY Y (eulerCoeff c)) ∧
    ∀ p : ℕ, p.Prime → ∀ x : ℂ, ‖x‖ < 1 →
      HasSum (fun k : ℕ => toCoeff (eulerCoeff c) (p ^ k) * x ^ k)
        (1 - (c p : ℂ) * x - (eta p : ℂ) * (c p : ℂ) * x ^ 3 + (eta p : ℂ) * x ^ 4)⁻¹ := by
  have ha0 : eulerCoeff c 0 = 0 := ec_zero c
  have hram := ec_ramanujan c hc
  -- (S2), (S3): Gu–Iskander's continuation of the Mellin transform (9.5) of the theta function
  have hcont : Selberg.Continuation (toCoeff (eulerCoeff c)) (archY hY) 0 (gY Y (eulerCoeff c)) :=
    Selberg.theta_continuation hram (toCoeff_conj _) (by norm_num) (qY_pos hY)
      (theta_symmetry Y _ ha0 hθ)
  refine ⟨(Selberg.member_iff_selbergClass _).mp
    ⟨ec_isMultiplicative c, hram, ec_euler c hc, archY hY, 0, _, hcont⟩,
    hcont, fun p hp x hx => ?_⟩
  have hpow : ∀ k, toCoeff (eulerCoeff c) (p ^ k) = localCoeff (eta p) (c p) k := fun k => by
    rw [toCoeff_of_ne _ (pow_ne_zero _ hp.ne_zero), ec_prime_pow c hp]
  simp_rw [hpow]
  exact lc_hasSum (eta_sign p) (hc p) hx

/-- Theorem 1.2 (iv). -/
theorem diag_aux : ∀ᶠ Y : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∀ c : ℕ → ℝ, Admissible Y δ c → (∀ q, |cPlant Y q| ≤ δ) →
      Selberg.DiagonalLaw (toCoeff (eulerCoeff (cTot Y c))) 0 ∧
      toCoeff (eulerCoeff (cTot Y c)) ≠ 1 := by
  filter_upwards [good_eventually] with Y hY δ _ hδ c hc hpl
  have hct := tot_abs_le hδ hc hpl
  refine ⟨⟨1, Filter.Eventually.of_forall fun x => ?_⟩, ?_⟩
  · -- `|a(p)|²/p = c_p²/p ≤ |c_p| p^{-κ}`
    have hterm : ∀ p ∈ Selberg.primesTo x,
        ‖toCoeff (eulerCoeff (cTot Y c)) p‖ ^ 2 / (p : ℝ) ≤ |cTot Y c p| * xw p := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.1 hp).2
      rw [toCoeff_of_ne _ hpp.ne_zero, ec_prime _ hpp, Complex.norm_real, Real.norm_eq_abs]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      have hx : (p : ℝ)⁻¹ ≤ xw p := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by unfold κ; norm_num)
      calc |cTot Y c p| ^ 2 / (p : ℝ) = |cTot Y c p| * (|cTot Y c p| * (p : ℝ)⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ |cTot Y c p| * (1 * xw p) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (hct p) hx (by positivity) zero_le_one)
              (abs_nonneg _)
        _ = |cTot Y c p| * xw p := by ring
    have hsum : Selberg.diag (toCoeff (eulerCoeff (cTot Y c))) x ≤ 26 / 100 :=
      (Finset.sum_le_sum hterm).trans (tot_sum_le hY hδ hc _)
    have h0 : 0 ≤ Selberg.diag (toCoeff (eulerCoeff (cTot Y c))) x :=
      Finset.sum_nonneg (fun p _ => by positivity)
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rw [abs_of_nonneg h0]
    linarith
  · -- `a(81) = A_4(χ(3), c_3) = A_4(χ(3), 0) = -χ(3) = 1`, by (13.4)
    intro h
    have h81 := DFunLike.congr_fun h 81
    have h3 : cTot Y c 3 = 0 := by
      have hb : 3 ∉ block Y := fun hb => by
        have h1 := (hY.1 3 hb).2.1
        have h100 := hY.2.1
        push_cast at h1
        linarith
      have hc3 : c 3 = 0 := by
        by_contra h'
        have := (hc.1 3 h').2
        have := hY.2.2.2
        omega
      simp [cTot, cPlant, hb, hc3]
    rw [toCoeff_of_ne _ (by norm_num), show (81 : ℕ) = 3 ^ 4 by norm_num,
      ec_prime_pow _ Nat.prime_three, h3, lc_at_zero, eta_three,
      ArithmeticFunction.one_apply_ne (by norm_num)] at h81
    norm_num at h81

end EulerAux
end SF
