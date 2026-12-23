import SelbergFPRS.Params
import SelbergFPRS.Euler
import SelbergFPRS.Statement

/-!
# The local data of §13.4: the polynomials `Q_{t,η}`, the character `χ₋₄` mod `N`, the Euler product

Axioms 3–5 of §13.4. `Q_{t,η}(X) = 1 - tX - ηtX^3 + ηX^4` (13.1) has constant term `1`,
`X`-coefficient `-t`, `X^4`-coefficient `η`, and degree `4` when `η ≠ 0`. The central character is
`χ₋₄` lifted to the modulus `N = 2^{4k+8}` (`4 ∣ N`). The Euler product (Axiom 3) is Mathlib's
Euler product for multiplicative coefficients, with the local sums of `selberg_of_theta`.
-/

noncomputable section
open Polynomial

namespace SF
namespace FPRSAux

/-! ### The local polynomial `Q_{t,η}` (13.1) -/

theorem Qpoly_eval (t η x : ℂ) :
    (Qpoly t η).eval x = 1 - t * x - η * t * x ^ 3 + η * x ^ 4 := by
  simp [Qpoly]

theorem Qpoly_coeff_zero (t η : ℂ) : (Qpoly t η).coeff 0 = 1 := by
  simp [Qpoly, coeff_X, coeff_X_pow, coeff_one, mul_assoc]

theorem Qpoly_coeff_one (t η : ℂ) : (Qpoly t η).coeff 1 = -t := by
  simp [Qpoly, coeff_X_pow, coeff_one, mul_assoc, coeff_C_mul]

theorem Qpoly_coeff_four (t η : ℂ) : (Qpoly t η).coeff 4 = η := by
  simp [Qpoly, coeff_X_pow, coeff_one, mul_assoc, coeff_C_mul]

theorem Qpoly_natDegree_le (t η : ℂ) : (Qpoly t η).natDegree ≤ 4 := by
  unfold Qpoly
  compute_degree

theorem Qpoly_natDegree {t η : ℂ} (hη : η ≠ 0) : (Qpoly t η).natDegree = 4 :=
  natDegree_eq_of_le_of_coeff_ne_zero (Qpoly_natDegree_le t η) (by rw [Qpoly_coeff_four]; exact hη)

theorem Qpoly_zero_zero : Qpoly 0 0 = 1 := by
  simp [Qpoly]

/-! ### `χ₋₄` at primes -/

theorem chi4_two : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide

theorem chi4_odd_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ZMod.χ₄ (p : ZMod 4) = 1 ∨ ZMod.χ₄ (p : ZMod 4) = -1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have h : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  simp only [h, one_ne_zero, ↓reduceIte]
  split_ifs <;> simp

theorem eta_cast (n : ℕ) : ((eta n : ℝ) : ℂ) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
  simp [eta]

theorem eta_odd_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : eta p = -1 ∨ eta p = 1 := by
  rcases chi4_odd_prime hp h2 with h | h <;> simp [eta, h]

/-- A prime divides `N = 2^{4k+8}` iff it is `2`. -/
theorem prime_dvd_N {p : ℕ} (hp : p.Prime) (k : ℕ) : p ∣ 2 ^ (4 * k + 8) ↔ p = 2 := by
  constructor
  · intro h
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
  · rintro rfl
    exact dvd_pow_self 2 (by omega)

/-! ### The central character: `χ₋₄` modulo `N` (Axiom 5) -/

theorem four_dvd_N (k : ℕ) : 4 ∣ 2 ^ (4 * k + 8) := by
  have : 2 ^ 2 ∣ 2 ^ (4 * k + 8) := pow_dvd_pow 2 (by omega)
  simpa using this

/-- `χ₋₄` as a Dirichlet character mod `4` with values in `ℂ`. -/
def chi4C : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

/-- `χ₋₄` as a character modulo `N = 2^{4k+8}`. -/
def chiN (k : ℕ) : DirichletCharacter ℂ (2 ^ (4 * k + 8)) :=
  DirichletCharacter.changeLevel (four_dvd_N k) chi4C

theorem chi4C_apply (x : ZMod 4) : chi4C x = ((ZMod.χ₄ x : ℤ) : ℂ) := by
  simp [chi4C, MulChar.ringHomComp_apply]

theorem chiN_apply (k n : ℕ) :
    chiN k (n : ZMod (2 ^ (4 * k + 8))) = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
  rcases Nat.even_or_odd n with he | ho
  · -- both vanish at even `n`
    have h1 : ¬ IsUnit (n : ZMod (2 ^ (4 * k + 8))) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hc
      have h2 : Nat.Coprime n 2 := (Nat.coprime_pow_right_iff (by omega) n 2).mp hc
      rw [Nat.coprime_two_right] at h2
      exact (Nat.not_even_iff_odd.mpr h2) he
    rw [MulChar.map_nonunit _ h1, ZMod.χ₄_nat_eq_if_mod_four]
    simp [Nat.even_iff.mp he]
  · have hc : IsCoprime (n : ℤ) ((2 ^ (4 * k + 8) : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr ho)
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' chi4C (four_dvd_N k) hc
    simp only [Int.cast_natCast] at h
    rw [chiN, h, chi4C_apply]

theorem chiN_neg_one (k : ℕ) : chiN k (-1) = -1 := by
  have hc : IsCoprime (-1 : ℤ) ((2 ^ (4 * k + 8) : ℕ) : ℤ) := isCoprime_one_left.neg_left
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' chi4C (four_dvd_N k) hc
  simp only [Int.cast_neg, Int.cast_one] at h
  rw [chiN, h, chi4C_apply]
  have : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  rw [this]
  simp

/-! ### The Euler product (Axiom 3) -/

/-- For multiplicative `a` with `∑ a(n) n^{-s}` absolutely convergent, and local sums
`∑_e a(p^e) p^{-es} = E_p`: `∏_p E_p = L(s)`, and `∑_p |E_p - 1| < ∞`. -/
theorem euler_hasProd {a : ArithmeticFunction ℂ} (h1 : a 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → a (m * n) = a m * a n) {s : ℂ} (hs : LSeriesSummable a s)
    (E : ℕ → ℂ) (hE : ∀ p : ℕ, p.Prime →
      HasSum (fun e : ℕ => a (p ^ e) * ((p : ℂ) ^ (-s)) ^ e) (E p)) :
    HasProd (fun p : Nat.Primes => E p) (LSeries a s) ∧
      Summable (fun p : Nat.Primes => ‖E p - 1‖) := by
  set f : ℕ → ℂ := LSeries.term a s with hf
  have hf0 : f 0 = 0 := LSeries.term_zero _ _
  have hf1 : f 1 = 1 := by simp [hf, h1]
  have hfmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n hmn
    rcases eq_or_ne m 0 with rfl | hm
    · simp [hf0]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf0]
    rw [hf, LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, hmul hmn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hsum : Summable (‖f ·‖) := hs.norm
  have hpe : ∀ p : ℕ, p.Prime → ∀ e : ℕ, f (p ^ e) = a (p ^ e) * ((p : ℂ) ^ (-s)) ^ e := by
    intro p hp e
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    rw [hf, LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero), Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_nat_mul, div_eq_mul_inv,
      ← Complex.cpow_neg]
    ring_nf
  have hEf : ∀ p : Nat.Primes, HasSum (fun e : ℕ => f ((p : ℕ) ^ e)) (E p) := fun p => by
    simpa only [hpe p p.2] using hE p p.2
  refine ⟨?_, ?_⟩
  · have H := EulerProduct.eulerProduct_hasProd hf1 hfmul hsum hf0
    simp only [fun p : Nat.Primes => (hEf p).tsum_eq] at H
    exact H
  · have hinj : Function.Injective (fun x : Nat.Primes × ℕ => (x.1 : ℕ) ^ (x.2 + 1)) := by
      intro x y hxy
      obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj x.1.2 y.1.2 hxy
      exact Prod.ext (Subtype.ext h1) h2
    have hS : Summable (fun x : Nat.Primes × ℕ => ‖f ((x.1 : ℕ) ^ (x.2 + 1))‖) :=
      hsum.comp_injective hinj
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hS.prod
    have hshift : HasSum (fun e : ℕ => f ((p : ℕ) ^ (e + 1))) (E p - 1) := by
      have h := (hasSum_nat_add_iff' 1).mpr (hEf p)
      simpa [hf1] using h
    rw [← hshift.tsum_eq]
    exact norm_tsum_le_tsum_norm (hS.prod_factor p)

end FPRSAux
end SF
