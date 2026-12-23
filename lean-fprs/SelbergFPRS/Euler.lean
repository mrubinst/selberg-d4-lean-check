import SelbergFPRS.Params
import SelbergFPRS.Primes
import SelbergFPRS.Euler.Axioms

/-!
# The Euler product: Lemmas 13.1 and 7.2 (via Lemma 13.2), and Theorem 1.5 (i)

Module **Euler**. Uses `block_mem`, `plant_small` (Primes) and the definitions in `Params`.
The degree-10 formalization (`../lean/SelbergD10/Euler*`, `../lean/SelbergD10/Axioms*`) has the
same structure (there `P_t = 1 - tX + tX^9 - X^{10}`, `k = 5`) and may be copied and adapted.
-/

noncomputable section
open Real Filter

namespace SF

open EulerAux

/-! ### Local coefficients (Lemma 13.1)

`localCoeff e t` are the coefficients of `1 / Q_{t,e}(X)`, `Q_{t,e}(X) = 1 - tX - etX^3 + eX^4`, for a
sign `e ∈ {-1, 0, 1}` (`IsSign e`). -/

/-- `e ∈ {-1, 0, 1}`. -/
def IsSign (e : ℝ) : Prop := e = -1 ∨ e = 0 ∨ e = 1

theorem eta_isSign (n : ℕ) : IsSign (eta n) :=
  eta_sign n

theorem eta_two : eta 2 = 0 :=
  eta_two_aux

theorem localCoeff_zero (e t : ℝ) : localCoeff e t 0 = 1 :=
  lc_zero e t

/-- (13.2). -/
theorem localCoeff_one (e t : ℝ) : localCoeff e t 1 = t :=
  lc_one e t

theorem localCoeff_two (e t : ℝ) : localCoeff e t 2 = t ^ 2 :=
  lc_two e t

theorem localCoeff_three (e t : ℝ) : localCoeff e t 3 = t ^ 3 + e * t :=
  lc_three e t

/-- (13.4): `1 / Q_{0,e}(X) = ∑ (-e)^m X^{4m}`. -/
theorem localCoeff_at_zero (e : ℝ) (k : ℕ) :
    localCoeff e 0 k = if 4 ∣ k then (-e) ^ (k / 4) else 0 :=
  lc_at_zero e k

/-- (13.2), Lemma 13.1: `|A_j| ≤ binom(j+3, 3)` for `|t| ≤ 1`. -/
theorem localCoeff_abs_le {e t : ℝ} (he : IsSign e) (ht : |t| ≤ 1) (j : ℕ) :
    |localCoeff e t j| ≤ ((j + 3).choose 3 : ℝ) :=
  lc_abs_le he ht j

/-- (13.3), Lemma 13.1: `|A_j(t) - A_j(t')| ≤ 2 binom(j+7, 7) |t - t'|` for `|t|, |t'| ≤ 1`. -/
theorem localCoeff_lip {e t t' : ℝ} (he : IsSign e) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1) (j : ℕ) :
    |localCoeff e t j - localCoeff e t' j| ≤ 2 * ((j + 7).choose 7 : ℝ) * |t - t'| :=
  lc_lip he ht ht' j

/-- The local series is `1 / Q_{t,e}(X)`. -/
theorem localCoeff_hasSum {e t : ℝ} (he : IsSign e) (ht : |t| ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ => (localCoeff e t k : ℂ) * x ^ k)
      (1 - (t : ℂ) * x - (e : ℂ) * (t : ℂ) * x ^ 3 + (e : ℂ) * x ^ 4)⁻¹ :=
  lc_hasSum he ht hx

/-- Lemma 13.1: for `e ≠ 0` and `|t| ≤ 1`, every root of `Q_{t,e}` has modulus one, and
`Q_{t,e}(X) = ∏ (1 - α_j X)` with four inverse roots `α_j` of modulus one. For `e = 0`, `t = 0`,
`Q = 1`. -/
theorem localPoly_factor {e t : ℝ} (he : e = -1 ∨ e = 1) (ht : |t| ≤ 1) :
    ∃ α : Fin 4 → ℂ, (∀ j, ‖α j‖ = 1) ∧ ∀ x : ℂ,
      1 - (t : ℂ) * x - (e : ℂ) * (t : ℂ) * x ^ 3 + (e : ℂ) * x ^ 4 = ∏ j, (1 - α j * x) :=
  local_factor he ht

/-! ### The Euler product coefficients -/

theorem eulerCoeff_zero (c : ℕ → ℝ) : eulerCoeff c 0 = 0 :=
  ec_zero c

theorem eulerCoeff_one (c : ℕ → ℝ) : eulerCoeff c 1 = 1 :=
  ec_one c

theorem eulerCoeff_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    eulerCoeff c (p ^ k) = localCoeff (eta p) (c p) k :=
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
is `Q_{c_p,χ(p)}(p^{-s})^{-1}`. The proof is that of §9 (Section 13.4: it uses the roots of the local
polynomials only through their modulus). -/
theorem selberg_of_theta (Y : ℕ) (hY : 0 < Y) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hθ : ∀ t : ℝ, 0 < t →
      thetaSum Y (eulerCoeff c) t = t ^ (-(2 : ℝ)) * thetaSum Y (eulerCoeff c) (1 / t)) :
    Selberg.SelbergClass (toCoeff (eulerCoeff c)) ∧
    Selberg.Continuation (toCoeff (eulerCoeff c)) (archY hY) 0 (gY Y (eulerCoeff c)) ∧
    ∀ p : ℕ, p.Prime → ∀ x : ℂ, ‖x‖ < 1 →
      HasSum (fun k : ℕ => toCoeff (eulerCoeff c) (p ^ k) * x ^ k)
        (1 - (c p : ℂ) * x - (eta p : ℂ) * (c p : ℂ) * x ^ 3 + (eta p : ℂ) * x ^ 4)⁻¹ :=
  selberg_of_theta_aux Y hY c hc hθ

/-- Theorem 1.2 (iv): `∑_{p ≤ x} |a(p)|²/p` is bounded, and `a ≠ 1`. -/
theorem diag_bounded : ∀ᶠ Y : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∀ c : ℕ → ℝ, Admissible Y δ c → (∀ q, |cPlant Y q| ≤ δ) →
      Selberg.DiagonalLaw (toCoeff (eulerCoeff (cTot Y c))) 0 ∧
      toCoeff (eulerCoeff (cTot Y c)) ≠ 1 :=
  diag_aux

end SF
