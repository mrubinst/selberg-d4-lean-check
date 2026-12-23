import SelbergFPRS.Params
import SelbergFPRS.Euler

/-!
# The completed function `Λ(s) = ∫_0^∞ t^{2s-1} Θ(t) dt` (9.5): convergence and vertical strips

The theta relation (9.1) makes `Θ` decay rapidly at both ends (`Θ(t) ≪ e^{-πt/√B}` for `t ≥ 1`, and
`Θ(1/t) = t^2 Θ(t)`), so the Mellin integral converges absolutely for every `s` (Gu–Iskander's
strong FE pair, as in their `mellin_entire_reflect`). Bounding `t^{σ-1} ≤ t^{σ₁-1} + t^{σ₂-1}`
for `σ₁ ≤ σ ≤ σ₂` then bounds `Λ` in the strip (Axiom 2a; paper: (9.4)–(9.6) and §13.4).
-/

noncomputable section
open Real Filter MeasureTheory Set Selberg
open scoped ComplexConjugate

namespace SF
namespace FPRSAux

theorem toCoeff_apply (a : ℕ → ℝ) (n : ℕ) : toCoeff a n = if n = 0 then 0 else (a n : ℂ) := rfl

theorem toCoeff_of_ne (a : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) : toCoeff a n = a n := by
  simp [toCoeff_apply, hn]

/-- Real coefficients. -/
theorem toCoeff_conj (a : ℕ → ℝ) (n : ℕ) : conj (toCoeff a n) = toCoeff a n := by
  rw [toCoeff_apply]
  split_ifs <;> simp

/-- `a(c)` is multiplicative. -/
theorem ec_isMultiplicative (c : ℕ → ℝ) : (toCoeff (eulerCoeff c)).IsMultiplicative := by
  refine ⟨by simp [toCoeff_apply, eulerCoeff_one], fun {m n} h => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at h
    subst h
    simp [toCoeff_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_right] at h
    subst h
    simp [toCoeff_apply]
  rw [toCoeff_of_ne _ (mul_ne_zero hm hn), toCoeff_of_ne _ hm, toCoeff_of_ne _ hn,
    eulerCoeff_mul c h]
  push_cast
  ring

/-- Gu–Iskander's theta series with `k = 2`, `q = π / Y` is `Θ` of (9.1): `q n^{1/2} = π √(n/B)`. -/
theorem theta_eq (Y : ℕ) (a : ℕ → ℝ) (ha : a 0 = 0) (t : ℝ) :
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
theorem theta_symmetry (Y : ℕ) (a : ℕ → ℝ) (ha : a 0 = 0)
    (hθ : ∀ t : ℝ, 0 < t → thetaSum Y a t = t ^ (-(2 : ℝ)) * thetaSum Y a (1 / t)) :
    Selberg.ThetaSymmetry (Selberg.theta (toCoeff a) 2 (qY Y)) 2 := by
  intro t ht
  rw [theta_eq Y a ha, theta_eq Y a ha, hθ t ht, ← Complex.ofReal_mul, ← mul_assoc,
    ← Real.rpow_add ht]
  norm_num

/-- The Mellin integral of `Θ` converges absolutely for every `s` (strong FE pair). -/
theorem theta_mellinConvergent {a : Coeff} (ha : Ramanujan a) {k q : ℝ} (hk : 0 < k) (hq : 0 < q)
    (h : ThetaSymmetry (theta a k q) k) (s : ℂ) : MellinConvergent (theta a k q) s := by
  have hf := theta_continuous ha hk hq
  have hd := theta_decay ha hk hq
  let P : WeakFEPair ℂ :=
    { f := theta a k q, g := theta a k q, k := k, ε := 1, f₀ := 0, g₀ := 0
      hf_int := hf.locallyIntegrableOn measurableSet_Ioi
      hg_int := hf.locallyIntegrableOn measurableSet_Ioi
      hk := hk, hε := one_ne_zero
      h_feq := fun x hx => by simpa using h x hx
      hf_top := fun r => by simpa using hd.rapid r
      hg_top := fun r => by simpa using hd.rapid r }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  exact (hP.hasMellin s).1

/-- A Mellin transform converging absolutely everywhere is bounded in vertical strips. -/
theorem mellin_strip_bound {f : ℝ → ℂ} (hf : ∀ s : ℂ, MellinConvergent f s) (σ₁ σ₂ : ℝ) :
    ∃ C : ℝ, ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ → ‖mellin f z‖ ≤ C := by
  set g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ ((σ₁ : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((σ₂ : ℂ) - 1) • f t‖
  have hg : IntegrableOn g (Ioi 0) := (hf σ₁).norm.add (hf σ₂).norm
  refine ⟨∫ t in Ioi (0 : ℝ), g t, fun z h1 h2 => ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hg ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  simp only [g, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re]
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht0 h (show σ₁ - 1 ≤ z.re - 1 by linarith)
    have := Real.rpow_nonneg ht0.le (σ₂ - 1)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (show z.re - 1 ≤ σ₂ - 1 by linarith)
    have := Real.rpow_nonneg ht0.le (σ₁ - 1)
    linarith

end FPRSAux
end SF
