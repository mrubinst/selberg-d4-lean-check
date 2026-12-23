import SelbergFPRS.Params
import SelbergFPRS.Primes
import SelbergFPRS.Euler.Axioms

/-!
# The Euler product: Lemma 7.1, (7.1)–(7.2), (7.15), Lemma 7.2, and Theorem 1.2 (i), (ii), (iv)

Module **Euler**. Uses `block_mem`, `plant_small` (Primes) and the definitions in `Params`.
The degree-10 formalization (`../lean/SelbergD10/Euler*`, `../lean/SelbergD10/Axioms*`) has the
same structure (there `P_t = 1 - tX + tX^9 - X^{10}`, `k = 5`) and may be copied and adapted.
-/

noncomputable section
open Real Filter

namespace SF

open EulerAux

/-! ### Local coefficients -/

theorem localCoeff_zero (t : ℝ) : localCoeff t 0 = 1 :=
  lc_zero t

/-- (7.2). -/
theorem localCoeff_one (t : ℝ) : localCoeff t 1 = t :=
  lc_one t

theorem localCoeff_two (t : ℝ) : localCoeff t 2 = t ^ 2 :=
  lc_two t

theorem localCoeff_three (t : ℝ) : localCoeff t 3 = t ^ 3 - t :=
  lc_three t

/-- `localCoeff 0 k = 1` if `4 ∣ k`, else `0`. -/
theorem localCoeff_at_zero (k : ℕ) : localCoeff 0 k = if 4 ∣ k then 1 else 0 :=
  lc_at_zero k

/-- (7.1): `|A_j(t)| ≤ binom(j+3, 3)` for `|t| ≤ 1`. -/
theorem localCoeff_abs_le {t : ℝ} (ht : |t| ≤ 1) (j : ℕ) :
    |localCoeff t j| ≤ ((j + 3).choose 3 : ℝ) :=
  lc_abs_le ht j

/-- (7.15), integrated: `|A_j(t) - A_j(t')| ≤ 2 binom(j+7, 7) |t - t'|` for `|t|, |t'| ≤ 1`. -/
theorem localCoeff_lip {t t' : ℝ} (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (j : ℕ) :
    |localCoeff t j - localCoeff t' j| ≤ 2 * ((j + 7).choose 7 : ℝ) * |t - t'| :=
  lc_lip ht ht' j

/-- The local series is `1 / P_t(X)`. -/
theorem localCoeff_hasSum {t : ℝ} (ht : |t| ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (localCoeff t k : ℂ) * x ^ k)
      (1 - (t : ℂ) * x + (t : ℂ) * x ^ 3 - x ^ 4)⁻¹ :=
  lc_hasSum ht hx

/-! ### The Euler product coefficients -/

theorem eulerCoeff_zero (c : ℕ → ℝ) : eulerCoeff c 0 = 0 :=
  ec_zero c

theorem eulerCoeff_one (c : ℕ → ℝ) : eulerCoeff c 1 = 1 :=
  ec_one c

theorem eulerCoeff_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    eulerCoeff c (p ^ k) = localCoeff (c p) k :=
  ec_prime_pow c hp k

theorem eulerCoeff_mul (c : ℕ → ℝ) {m n : ℕ} (h : m.Coprime n) :
    eulerCoeff c (m * n) = eulerCoeff c m * eulerCoeff c n :=
  ec_mul c h

/-- Lemma 7.2: uniformly on the box, `∑ |a(n)| n^{-κ} < 2` and `‖z(c)‖_in ≤ C₀`. -/
theorem mass_bound : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ Y : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∀ c : ℕ → ℝ, Admissible Y δ c → (∀ q, |cPlant Y q| ≤ δ) →
      WSummable (eulerCoeff (cTot Y c)) ∧ wnorm (eulerCoeff (cTot Y c)) < 2 ∧
      InBounded (zIn Y c) ∧ innorm (zIn Y c) ≤ C₀ :=
  mass_bound_aux

/-! ### Theorem 1.2 (i), (ii), (iv) -/

/-- §9: if `|c_p| ≤ 1` for all `p` and the theta relation (9.1) holds for `a(c)`, then `a(c)` is
in the Selberg class, entire with the gamma data `archY` (degree 4), and its Euler factor at `p`
is `P_{c_p}(p^{-s})^{-1}`. -/
theorem selberg_of_theta (Y : ℕ) (hY : 0 < Y) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hθ : ∀ t : ℝ, 0 < t →
      thetaSum Y (eulerCoeff c) t = t ^ (-(2 : ℝ)) * thetaSum Y (eulerCoeff c) (1 / t)) :
    Selberg.SelbergClass (toCoeff (eulerCoeff c)) ∧
    Selberg.Continuation (toCoeff (eulerCoeff c)) (archY hY) 0 (gY Y (eulerCoeff c)) ∧
    ∀ p : ℕ, p.Prime → ∀ x : ℂ, ‖x‖ < 1 →
      HasSum (fun k : ℕ => toCoeff (eulerCoeff c) (p ^ k) * x ^ k)
        (1 - (c p : ℂ) * x + (c p : ℂ) * x ^ 3 - x ^ 4)⁻¹ :=
  selberg_of_theta_aux Y hY c hc hθ

/-- Theorem 1.2 (iv): `∑_{p ≤ x} |a(p)|²/p` is bounded, and `a ≠ 1`. -/
theorem diag_bounded : ∀ᶠ Y : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∀ c : ℕ → ℝ, Admissible Y δ c → (∀ q, |cPlant Y q| ≤ δ) →
      Selberg.DiagonalLaw (toCoeff (eulerCoeff (cTot Y c))) 0 ∧
      toCoeff (eulerCoeff (cTot Y c)) ≠ 1 :=
  diag_aux

end SF
