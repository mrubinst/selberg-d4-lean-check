import SelbergFPRS.Params

/-!
# The local factors `Q_{t,e}(X)^{-1}` (Lemma 13.1, (13.2)–(13.4))

`Q_{t,e}(X) = 1 - tX - etX^3 + eX^4` with a sign `e ∈ {-1, 0, 1}` (`e = χ₋₄(p)`). For `|t| ≤ 1`:
* `e = ±1`: every root of `Q_{t,e}` has modulus `1` (Lemma 13.1). Proved here, as in the d4
  formalization of Lemma 7.1, by the Blaschke identity `|1 - tX|^2 - |X - t|^2 = (1-t^2)(1-|X|^2)`
  (from `Q = (1 - tX) + eX^3(X - t)`) and the reciprocity `X^4 Q(1/X) = e Q(X)`; the paper uses the
  real factorizations (13.4) instead. See `notes/Euler.md`.
* `e = 0`: `Q_{t,0} = 1 - tX`, inverse roots `t, 0, 0, 0`, all of modulus `≤ 1`.
So `Q_{t,e}(X) = ∏_{l=1}^4 (1 - α_l X)` with `|α_l| ≤ 1` (`= 1` if `e ≠ 0`). The coefficients
`A_k(t)` of `1 / Q_{t,e}(X)` (`localCoeff e t k`) are the complete homogeneous polynomials of
degree `k` in the `α_l`, so
* `|A_k(t)| ≤ binom(k+3, 3)` (13.2) and `|A_k(t)| ≤ (k+1)^4`;
* `∑ A_k(t) x^k = Q_{t,e}(x)^{-1}` for `|x| < 1`;
* `log Q_{t,e}(x)^{-1} = ∑_k (∑_l α_l^k / k) x^k`;
* `1/Q_t - 1/Q_{t'} = (t - t')(X + eX^3) / (Q_t Q_{t'})` (13.3), whence
  `|A_j(t) - A_j(t')| ≤ 2 binom(j+7, 7) |t - t'|` (`1/(Q_t Q_{t'})` is a product of 8 geometric
  series with parameters of modulus `≤ 1`).

Adapted from the d4 formalization (`../lean_d4/SelbergD4/Euler/Local.lean`).
-/

noncomputable section
open Finset

namespace SF
namespace EulerAux

/-! ## The sign `η(n) = χ₋₄(n)` -/

lemma eta_sign (n : ℕ) : eta n = -1 ∨ eta n = 0 ∨ eta n = 1 := by
  rw [eta, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

lemma eta_abs_le (n : ℕ) : |eta n| ≤ 1 := by
  rcases eta_sign n with h | h | h <;> rw [h] <;> norm_num

lemma eta_two_aux : eta 2 = 0 := by
  rw [eta, ZMod.χ₄_nat_eq_if_mod_four]
  norm_num

lemma eta_three : eta 3 = -1 := by
  rw [eta, ZMod.χ₄_nat_eq_if_mod_four]
  norm_num

lemma sign_abs_le {e : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) : |e| ≤ 1 := by
  rcases he with rfl | rfl | rfl <;> norm_num

/-! ## The recursion (13.1) -/

lemma lc_zero (e t : ℝ) : localCoeff e t 0 = 1 := by
  rw [localCoeff]

lemma lc_succ (e t : ℝ) (k : ℕ) : localCoeff e t (k + 1) =
    t * localCoeff e t k + (if 2 ≤ k then e * t * localCoeff e t (k - 2) else 0)
      - (if 3 ≤ k then e * localCoeff e t (k - 3) else 0) := by
  rw [localCoeff]

lemma lc_one (e t : ℝ) : localCoeff e t 1 = t := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, lc_succ, lc_zero]
  simp

lemma lc_two (e t : ℝ) : localCoeff e t 2 = t ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, lc_succ, lc_one]
  simp; ring

lemma lc_three (e t : ℝ) : localCoeff e t 3 = t ^ 3 + e * t := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, lc_succ, lc_two, lc_zero]
  simp; ring

/-- (13.4): `1 / Q_{0,e}(X) = ∑ (-e)^m X^{4m}`. -/
lemma lc_at_zero (e : ℝ) (k : ℕ) : localCoeff e 0 k = if 4 ∣ k then (-e) ^ (k / 4) else 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp [lc_zero]
    · rw [lc_succ]
      simp only [zero_mul, mul_zero, ite_self, zero_add]
      by_cases h3 : 3 ≤ k
      · rw [if_pos h3, ih (k - 3) (by omega)]
        by_cases hd : 4 ∣ k + 1
        · have hd' : 4 ∣ k - 3 := by omega
          have hq : (k + 1) / 4 = (k - 3) / 4 + 1 := by omega
          rw [if_pos hd, if_pos hd', hq, pow_succ]
          ring
        · have hd' : ¬ 4 ∣ k - 3 := by omega
          rw [if_neg hd, if_neg hd']
          ring
      · rw [if_neg h3, if_neg (by omega)]
        ring

/-! ## No roots inside the unit disc (Lemma 13.1, `e = ±1`) -/

lemma no_root_inside {e : ℝ} (he2 : e ^ 2 = 1) (t : ℝ) (ht : |t| ≤ 1) (X : ℂ) (hX1 : ‖X‖ < 1) :
    1 - (t : ℂ) * X - (e : ℂ) * (t : ℂ) * X ^ 3 + (e : ℂ) * X ^ 4 ≠ 0 := by
  intro hX
  -- `|1 - tX|^2 - |X - t|^2 = (1 - t^2)(1 - |X|^2)`
  have key : Complex.normSq (1 - (t : ℂ) * X) - Complex.normSq (X - t) =
      (1 - t ^ 2) * (1 - Complex.normSq X) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- `Q_{t,e}(X) = (1 - tX) + eX^3 (X - t)`
  have h1 : 1 - (t : ℂ) * X = -(e : ℂ) * X ^ 3 * (X - t) := by linear_combination hX
  have h2 : Complex.normSq (1 - (t : ℂ) * X) = Complex.normSq X ^ 3 * Complex.normSq (X - t) := by
    rw [h1, map_mul, map_mul, map_pow, Complex.normSq_neg, Complex.normSq_ofReal,
      show e * e = 1 by nlinarith, one_mul]
  have hN : Complex.normSq X < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg X]
  have hN0 : 0 ≤ Complex.normSq X := Complex.normSq_nonneg X
  have hA0 : 0 ≤ Complex.normSq (X - t) := Complex.normSq_nonneg _
  have ht2 : t ^ 2 ≤ 1 := by
    have := abs_le.1 ht; nlinarith
  have hN3 : Complex.normSq X ^ 3 < 1 := pow_lt_one₀ hN0 hN (by norm_num)
  rw [h2] at key
  have hA : Complex.normSq (X - t) = 0 := by
    have : 0 ≤ (1 - t ^ 2) * (1 - Complex.normSq X) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  rw [hA, mul_zero, sub_zero, zero_eq_mul] at key
  have hXt : X = t := sub_eq_zero.1 (Complex.normSq_eq_zero.1 hA)
  rcases key with h | h
  · have : Complex.normSq X = 1 := by
      rw [hXt, Complex.normSq_ofReal]; nlinarith
    linarith
  · linarith

/-- Lemma 13.1: for `e = ±1` and `|t| ≤ 1` every root of `Q_{t,e}` has modulus one. -/
lemma unit_roots {e : ℝ} (he2 : e ^ 2 = 1) (t : ℝ) (ht : |t| ≤ 1) (X : ℂ)
    (hX : 1 - (t : ℂ) * X - (e : ℂ) * (t : ℂ) * X ^ 3 + (e : ℂ) * X ^ 4 = 0) : ‖X‖ = 1 := by
  rcases lt_trichotomy ‖X‖ 1 with h | h | h
  · exact absurd hX (no_root_inside he2 t ht X h)
  · exact h
  · have hX0 : X ≠ 0 := by
      rintro rfl; norm_num at h
    have hY : ‖X⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    refine absurd ?_ (no_root_inside he2 t ht X⁻¹ hY)
    have hu : X * X⁻¹ = 1 := mul_inv_cancel₀ hX0
    have he2C : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he2
    -- `X^4 Q(1/X) = e Q(X)`
    have hrec : X ^ 4 * (1 - (t : ℂ) * X⁻¹ - (e : ℂ) * (t : ℂ) * X⁻¹ ^ 3 + (e : ℂ) * X⁻¹ ^ 4) =
        (e : ℂ) * (1 - (t : ℂ) * X - (e : ℂ) * (t : ℂ) * X ^ 3 + (e : ℂ) * X ^ 4) := by
      linear_combination
        (-(t : ℂ) * X ^ 3 - (e : ℂ) * (t : ℂ) * X * ((X * X⁻¹) ^ 2 + X * X⁻¹ + 1)
          + (e : ℂ) * ((X * X⁻¹) ^ 3 + (X * X⁻¹) ^ 2 + X * X⁻¹ + 1)) * hu
        + ((t : ℂ) * X ^ 3 - X ^ 4) * he2C
    rw [hX, mul_zero] at hrec
    exact (mul_eq_zero.1 hrec).resolve_left (pow_ne_zero _ hX0)

/-! ## Products of geometric series -/

/-- The geometric series `∑ β^k X^k = (1 - βX)^{-1}`. -/
def geomPS (β : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => β ^ k

/-- `∏_{β ∈ s} (1 - βX)^{-1}`. -/
def rootPS (s : Multiset ℂ) : PowerSeries ℂ := (s.map geomPS).prod

@[simp] lemma rootPS_zero : rootPS 0 = 1 := by simp [rootPS]

lemma rootPS_cons (β : ℂ) (s : Multiset ℂ) : rootPS (β ::ₘ s) = geomPS β * rootPS s := by
  simp [rootPS]

lemma rootPS_add (s s' : Multiset ℂ) : rootPS (s + s') = rootPS s * rootPS s' := by
  simp [rootPS, Multiset.map_add, Multiset.prod_add]

lemma coeff_geomPS (β : ℂ) (k : ℕ) : PowerSeries.coeff k (geomPS β) = β ^ k := by
  simp [geomPS]

lemma coeff_rootPS_cons (β : ℂ) (s : Multiset ℂ) (k : ℕ) :
    PowerSeries.coeff k (rootPS (β ::ₘ s)) =
      ∑ ij ∈ antidiagonal k, β ^ ij.1 * PowerSeries.coeff ij.2 (rootPS s) := by
  rw [rootPS_cons, PowerSeries.coeff_mul]
  simp only [coeff_geomPS]

lemma geomPS_mul (β : ℂ) : geomPS β * (1 - PowerSeries.C β * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, mul_left_comm, map_sub, PowerSeries.coeff_C_mul]
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_mul_X, coeff_geomPS, PowerSeries.coeff_one]
    simp
  · rw [PowerSeries.coeff_succ_mul_X, coeff_geomPS, coeff_geomPS, PowerSeries.coeff_one]
    rw [ite_eq_right (Nat.succ_ne_zero n)]
    ring

/-- `|coeff_k ∏_{β∈s} (1 - βX)^{-1}| ≤ (k+1)^{|s|}` when all `|β| ≤ 1`. -/
lemma rootPS_coeff_bound (s : Multiset ℂ) (hs : ∀ β ∈ s, ‖β‖ ≤ 1) (k : ℕ) :
    ‖PowerSeries.coeff k (rootPS s)‖ ≤ ((k : ℝ) + 1) ^ Multiset.card s := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rw [rootPS_zero, PowerSeries.coeff_one, Multiset.card_zero, pow_zero]
    split_ifs <;> simp
  | cons β s ih =>
    have hβ : ‖β‖ ≤ 1 := hs β (Multiset.mem_cons_self β s)
    have ih' := ih (fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ))
    rw [coeff_rootPS_cons, Multiset.card_cons, pow_succ']
    calc _ ≤ ∑ ij ∈ antidiagonal k, ‖β ^ ij.1 * PowerSeries.coeff ij.2 (rootPS s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ij ∈ antidiagonal k, ((k : ℝ) + 1) ^ Multiset.card s := by
          apply sum_le_sum
          intro ij hij
          have hj : (ij.2 : ℝ) ≤ k := by
            have := mem_antidiagonal.mp hij
            exact_mod_cast (show ij.2 ≤ k by omega)
          rw [norm_mul, norm_pow]
          calc ‖β‖ ^ ij.1 * ‖PowerSeries.coeff ij.2 (rootPS s)‖
              ≤ 1 * ((ij.2 : ℝ) + 1) ^ Multiset.card s :=
                mul_le_mul (pow_le_one₀ (norm_nonneg _) hβ) (ih' _) (norm_nonneg _) zero_le_one
            _ ≤ _ := by rw [one_mul]; gcongr
      _ = _ := by
          rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast
          ring

/-- The hockey stick: `∑_{i+j=k} multichoose m j = multichoose (m+1) k`. -/
lemma sum_antidiagonal_multichoose (m k : ℕ) :
    ∑ ij ∈ antidiagonal k, m.multichoose ij.2 = (m + 1).multichoose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only
    rw [ih, Nat.multichoose_succ_succ]

/-- `|coeff_k ∏_{β∈s} (1 - βX)^{-1}| ≤ multichoose |s| k` (the number of monomials of degree `k`
in `|s|` variables) when all `|β| ≤ 1`. -/
lemma rootPS_coeff_multichoose (s : Multiset ℂ) (hs : ∀ β ∈ s, ‖β‖ ≤ 1) (k : ℕ) :
    ‖PowerSeries.coeff k (rootPS s)‖ ≤ ((Multiset.card s).multichoose k : ℝ) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rw [rootPS_zero, PowerSeries.coeff_one, Multiset.card_zero]
    rcases k with _ | k
    · simp
    · simp
  | cons β s ih =>
    have hβ : ‖β‖ ≤ 1 := hs β (Multiset.mem_cons_self β s)
    have ih' := ih (fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ))
    rw [coeff_rootPS_cons, Multiset.card_cons, ← sum_antidiagonal_multichoose]
    push_cast
    refine (norm_sum_le _ _).trans (sum_le_sum fun ij _ => ?_)
    rw [norm_mul, norm_pow]
    calc ‖β‖ ^ ij.1 * ‖PowerSeries.coeff ij.2 (rootPS s)‖
        ≤ 1 * ((Multiset.card s).multichoose ij.2 : ℝ) :=
          mul_le_mul (pow_le_one₀ (norm_nonneg _) hβ) (ih' _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

lemma multichoose_eq_choose (m k : ℕ) : (m + 1).multichoose k = (k + m).choose m := by
  rw [Nat.multichoose_eq, show m + 1 + k - 1 = k + m by omega, Nat.choose_symm_add]

/-- For `|x| < 1` and all `|β| ≤ 1`, `∑_k coeff_k(∏ (1-βX)^{-1}) x^k` converges absolutely to
`∏ (1 - βx)^{-1}`. -/
lemma rootPS_hasSum (s : Multiset ℂ) (hs : ∀ β ∈ s, ‖β‖ ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun k => ‖PowerSeries.coeff k (rootPS s) * x ^ k‖) ∧
      HasSum (fun k => PowerSeries.coeff k (rootPS s) * x ^ k)
        (s.map fun β => (1 - β * x)⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    have hz : ∀ k, k ≠ 0 → PowerSeries.coeff k (rootPS 0) * x ^ k = 0 := by
      intro k hk
      simp [PowerSeries.coeff_one, hk]
    have h := hasSum_single (f := fun k => PowerSeries.coeff k (rootPS 0) * x ^ k) 0 hz
    refine ⟨(hasSum_single (f := fun k => ‖PowerSeries.coeff k (rootPS 0) * x ^ k‖) 0
      (fun k hk => by rw [hz k hk, norm_zero])).summable, ?_⟩
    simpa [PowerSeries.coeff_one] using h
  | cons β s ih =>
    obtain ⟨h1, h2⟩ := ih (fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ))
    have hβx : ‖β * x‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) (hs β (Multiset.mem_cons_self β s))) hx
    have hf : Summable fun i : ℕ => ‖(β * x) ^ i‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hβx
    have hfs : HasSum (fun i : ℕ => (β * x) ^ i) (1 - β * x)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hβx
    have key : ∀ k, PowerSeries.coeff k (rootPS (β ::ₘ s)) * x ^ k =
        ∑ ij ∈ antidiagonal k,
          (β * x) ^ ij.1 * (PowerSeries.coeff ij.2 (rootPS s) * x ^ ij.2) := by
      intro k
      rw [coeff_rootPS_cons, sum_mul]
      apply sum_congr rfl
      intro ij hij
      rw [← mem_antidiagonal.mp hij, pow_add, mul_pow]
      ring
    simp only [key, Multiset.map_cons, Multiset.prod_cons]
    have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm hf h1
    refine ⟨hsn, ?_⟩
    have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf h1
    rw [hfs.tsum_eq, h2.tsum_eq] at ht
    rw [ht]
    exact hsn.of_norm.hasSum

lemma rootPS_coeff_zero_one (s : Multiset ℂ) :
    PowerSeries.coeff 0 (rootPS s) = 1 ∧ PowerSeries.coeff 1 (rootPS s) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | cons β s ih =>
    rw [coeff_rootPS_cons, coeff_rootPS_cons, Multiset.sum_cons]
    have e1 : antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [e1, Finset.Nat.antidiagonal_zero, sum_singleton, sum_pair (by decide), ih.1, ih.2]
    exact ⟨by simp, by simp only [pow_zero, pow_one, one_mul, mul_one]; ring⟩

/-- `log ∏_{β∈s} (1 - βx)^{-1} = ∑_{j ≥ 1} (∑_β β^j) x^j / j` for `|x| < 1`. -/
lemma rootPS_log (s : Multiset ℂ) (hs : ∀ β ∈ s, ‖β‖ ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun j : ℕ => (s.map fun β => (β * x) ^ (j + 1) / ((j : ℂ) + 1)).sum)
        (s.map fun β => -Complex.log (1 - β * x)).sum ∧
      Complex.exp (s.map fun β => -Complex.log (1 - β * x)).sum =
        (s.map fun β => (1 - β * x)⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | cons β s ih =>
    obtain ⟨h1, h2⟩ := ih (fun γ hγ => hs γ (Multiset.mem_cons_of_mem hγ))
    have hβx : ‖β * x‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt
        (mul_le_of_le_one_left (norm_nonneg _) (hs β (Multiset.mem_cons_self β s))) hx
    have hne : 1 - β * x ≠ 0 := by
      intro h
      have h' : β * x = 1 := by linear_combination -h
      rw [h', norm_one] at hβx
      exact lt_irrefl _ hβx
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    refine ⟨(Complex.hasSum_taylorSeries_neg_log' hβx).add h1, ?_⟩
    rw [Complex.exp_add, h2, Complex.exp_neg, Complex.exp_log hne]

/-! ## The polynomial `Q_{t,e}` and its inverse roots -/

/-- `X^4 Q_{t,e}(1/X) = X^4 - tX^3 - etX + e`. -/
def Qpoly (e t : ℝ) : Polynomial ℂ :=
  Polynomial.X ^ 4 - Polynomial.C (t : ℂ) * Polynomial.X ^ 3
    - Polynomial.C ((e : ℂ) * (t : ℂ)) * Polynomial.X + Polynomial.C (e : ℂ)

lemma Qpoly_natDegree (e t : ℝ) : (Qpoly e t).natDegree = 4 := by
  unfold Qpoly; compute_degree!

lemma Qpoly_monic (e t : ℝ) : (Qpoly e t).Monic := by
  unfold Qpoly; monicity!

lemma eval_Qpoly (e t : ℝ) (x : ℂ) :
    (Qpoly e t).eval x = x ^ 4 - t * x ^ 3 - e * t * x + e := by
  simp [Qpoly]

/-- The roots of `X^4 Q_{t,e}(1/X)` have modulus `≤ 1`, and `= 1` if `e ≠ 0`. -/
lemma Qpoly_root_norm {e t : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (ht : |t| ≤ 1) {β : ℂ}
    (h : β ^ 4 - t * β ^ 3 - e * t * β + e = 0) : ‖β‖ ≤ 1 ∧ (e ≠ 0 → ‖β‖ = 1) := by
  rcases he with rfl | rfl | rfl
  · have hβ : ‖β‖ = 1 := by
      refine unit_roots (e := -1) (by norm_num) t ht β ?_
      push_cast at h ⊢
      linear_combination -h
    exact ⟨hβ.le, fun _ => hβ⟩
  · refine ⟨?_, fun h0 => absurd rfl h0⟩
    push_cast at h
    have h' : β ^ 3 * (β - t) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h3 | h3
    · rw [pow_eq_zero_iff (by norm_num)] at h3
      rw [h3, norm_zero]; exact zero_le_one
    · rw [sub_eq_zero.1 h3, Complex.norm_real, Real.norm_eq_abs]; exact ht
  · have hβ : ‖β‖ = 1 := by
      refine unit_roots (e := 1) (by norm_num) t ht β ?_
      push_cast at h ⊢
      linear_combination h
    exact ⟨hβ.le, fun _ => hβ⟩

/-- Lemma 13.1 in factored form: `Q_{t,e}(x) = ∏_{l=1}^{4} (1 - α_l x)` with `|α_l| ≤ 1`,
and `|α_l| = 1` if `e ≠ 0`. -/
theorem exists_roots {e : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ s : Multiset ℂ, Multiset.card s = 4 ∧ (∀ β ∈ s, ‖β‖ ≤ 1) ∧ (e ≠ 0 → ∀ β ∈ s, ‖β‖ = 1) ∧
      ∀ x : ℂ, 1 - t * x - e * t * x ^ 3 + e * x ^ 4 = (s.map fun β => 1 - β * x).prod := by
  have hcard : Multiset.card (Qpoly e t).roots = (Qpoly e t).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Qpoly_monic e t) hcard
  have hne : Qpoly e t ≠ 0 := (Qpoly_monic e t).ne_zero
  rw [Qpoly_natDegree] at hcard
  have hroot : ∀ β ∈ (Qpoly e t).roots, ‖β‖ ≤ 1 ∧ (e ≠ 0 → ‖β‖ = 1) := by
    intro β hβ
    have h := (Polynomial.mem_roots hne).mp hβ
    rw [Polynomial.IsRoot.def, eval_Qpoly] at h
    exact Qpoly_root_norm he ht h
  refine ⟨(Qpoly e t).roots, hcard, fun β hβ => (hroot β hβ).1,
    fun he0 β hβ => (hroot β hβ).2 he0, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have he := congrArg (Polynomial.eval x⁻¹) hprod
  simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, eval_Qpoly] at he
  have hu : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  calc 1 - t * x - e * t * x ^ 3 + e * x ^ 4
      = x ^ 4 * (x⁻¹ ^ 4 - t * x⁻¹ ^ 3 - e * t * x⁻¹ + e) := by
        linear_combination
          (-((x * x⁻¹) ^ 3 + (x * x⁻¹) ^ 2 + x * x⁻¹ + 1)
            + (t : ℂ) * x * ((x * x⁻¹) ^ 2 + x * x⁻¹ + 1) + (e : ℂ) * (t : ℂ) * x ^ 3) * hu
    _ = ((Qpoly e t).roots.map fun _ => x).prod *
          ((Qpoly e t).roots.map fun β => x⁻¹ - β).prod := by
        rw [he, Multiset.map_const', Multiset.prod_replicate, hcard]
    _ = ((Qpoly e t).roots.map fun β => x * (x⁻¹ - β)).prod := by
        rw [Multiset.prod_map_mul]
    _ = _ := by
        congr 1
        apply Multiset.map_congr rfl
        intro β _
        rw [mul_sub, mul_inv_cancel₀ hx]
        ring

/-- Lemma 13.1 with the four inverse roots indexed by `Fin 4` (`e = ±1`). -/
theorem local_factor {e t : ℝ} (he : e = -1 ∨ e = 1) (ht : |t| ≤ 1) :
    ∃ α : Fin 4 → ℂ, (∀ j, ‖α j‖ = 1) ∧ ∀ x : ℂ,
      1 - (t : ℂ) * x - (e : ℂ) * (t : ℂ) * x ^ 3 + (e : ℂ) * x ^ 4 = ∏ j, (1 - α j * x) := by
  have he' : e = -1 ∨ e = 0 ∨ e = 1 := by rcases he with h | h <;> simp [h]
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  obtain ⟨s, hcard, -, hs1, hP⟩ := exists_roots he' ht
  have hs := hs1 he0
  rw [← Multiset.coe_toList s] at hcard hs hP
  generalize s.toList = l at hcard hs hP
  rw [Multiset.coe_card] at hcard
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨f, l⟩⟩⟩⟩⟩ <;> simp at hcard
  refine ⟨![a, b, c, d], fun j => ?_, fun x => ?_⟩
  · fin_cases j <;> exact hs _ (by simp)
  · rw [hP x, Fin.prod_univ_four]
    simp [mul_assoc]

/-! ## The coefficients `A_k(t)` as power series coefficients -/

/-- The recurrence for `A_k`, in the form `coeff_n (Q_{t,e}(X) ∑ A_k(t) X^k) = [n = 0]`. -/
lemma lc_rec (e t : ℝ) (n : ℕ) :
    (localCoeff e t n : ℂ) - t * (if 1 ≤ n then (localCoeff e t (n - 1) : ℂ) else 0)
      - e * t * (if 3 ≤ n then (localCoeff e t (n - 3) : ℂ) else 0)
      + e * (if 4 ≤ n then (localCoeff e t (n - 4) : ℂ) else 0) = if n = 0 then 1 else 0 := by
  rcases n with _ | k
  · simp [lc_zero]
  · rw [lc_succ]
    have e1 : (3 ≤ k + 1) ↔ 2 ≤ k := by omega
    have e2 : (4 ≤ k + 1) ↔ 3 ≤ k := by omega
    have e3 : k + 1 - 3 = k - 2 := by omega
    have e4 : k + 1 - 4 = k - 3 := by omega
    by_cases h2 : 2 ≤ k <;> by_cases h3 : 3 ≤ k <;>
      simp [h2, h3, e1, e2, e3, e4]
    all_goals ring

/-- `Q_{t,e}(X)` as a formal power series. -/
def Pser (e t : ℝ) : PowerSeries ℂ :=
  1 - PowerSeries.C (t : ℂ) * PowerSeries.X - PowerSeries.C ((e : ℂ) * (t : ℂ)) * PowerSeries.X ^ 3
    + PowerSeries.C (e : ℂ) * PowerSeries.X ^ 4

/-- `∑ A_k(t) X^k` as a formal power series. -/
def Aser (e t : ℝ) : PowerSeries ℂ := PowerSeries.mk fun k => (localCoeff e t k : ℂ)

lemma Aser_mul_Pser (e t : ℝ) : Aser e t * Pser e t = 1 := by
  ext n
  have h : Aser e t * Pser e t = Aser e t - PowerSeries.C (t : ℂ) * (Aser e t * PowerSeries.X ^ 1)
      - PowerSeries.C ((e : ℂ) * (t : ℂ)) * (Aser e t * PowerSeries.X ^ 3)
      + PowerSeries.C (e : ℂ) * (Aser e t * PowerSeries.X ^ 4) := by
    rw [Pser]; ring
  rw [h]
  simp only [Aser, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  exact lc_rec e t n

lemma rootPS_mul_Pser (e t : ℝ) (s : Multiset ℂ)
    (hP : ∀ x : ℂ, 1 - t * x - e * t * x ^ 3 + e * x ^ 4 = (s.map fun β => 1 - β * x).prod) :
    rootPS s * Pser e t = 1 := by
  have hpoly : (1 - Polynomial.C (t : ℂ) * Polynomial.X
      - Polynomial.C ((e : ℂ) * (t : ℂ)) * Polynomial.X ^ 3
      + Polynomial.C (e : ℂ) * Polynomial.X ^ 4 : Polynomial ℂ) =
      (s.map fun β => 1 - Polynomial.C β * Polynomial.X).prod := by
    apply Polynomial.funext
    intro r
    simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    exact hP r
  have hps : Pser e t = (s.map fun β => 1 - PowerSeries.C β * PowerSeries.X).prod := by
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) hpoly
    rw [map_multiset_prod, Multiset.map_map] at h
    simpa [Function.comp_def, Polynomial.coeToPowerSeries.ringHom_apply, Pser] using h
  rw [hps, rootPS, ← Multiset.prod_map_mul]
  simp [geomPS_mul]

/-- `∑ A_k(t) X^k = ∏ (1 - α_l X)^{-1}` as formal power series. -/
theorem Aser_eq_rootPS (e t : ℝ) (s : Multiset ℂ)
    (hP : ∀ x : ℂ, 1 - t * x - e * t * x ^ 3 + e * x ^ 4 = (s.map fun β => 1 - β * x).prod) :
    Aser e t = rootPS s := by
  have h1 := Aser_mul_Pser e t
  have h2 := rootPS_mul_Pser e t s hP
  calc Aser e t = Aser e t * (rootPS s * Pser e t) := by rw [h2, mul_one]
    _ = rootPS s * (Aser e t * Pser e t) := by ring
    _ = rootPS s := by rw [h1, mul_one]

/-- Everything about `Q_{t,e}` used below. -/
theorem local_data {e t : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (ht : |t| ≤ 1) :
    ∃ s : Multiset ℂ, Multiset.card s = 4 ∧ (∀ β ∈ s, ‖β‖ ≤ 1) ∧
      (∀ k, (localCoeff e t k : ℂ) = PowerSeries.coeff k (rootPS s)) ∧ Aser e t = rootPS s ∧
      ∀ x : ℂ, 1 - t * x - e * t * x ^ 3 + e * x ^ 4 = (s.map fun β => 1 - β * x).prod := by
  obtain ⟨s, hcard, hs, -, hP⟩ := exists_roots he ht
  have hA := Aser_eq_rootPS e t s hP
  refine ⟨s, hcard, hs, fun k => ?_, hA, hP⟩
  rw [← hA, Aser, PowerSeries.coeff_mk]

/-! ## Bounds for the local coefficients -/

/-- `|A_k(t)| ≤ (k+1)^4`. -/
theorem lc_abs_le_pow {e t : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (ht : |t| ≤ 1) (k : ℕ) :
    |localCoeff e t k| ≤ ((k : ℝ) + 1) ^ 4 := by
  obtain ⟨s, hcard, hs, hk, -⟩ := local_data he ht
  have h := rootPS_coeff_bound s hs k
  rw [← hk, hcard, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- (13.2): `|A_k(t)| ≤ binom(k+3, 3)`. -/
theorem lc_abs_le {e t : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (ht : |t| ≤ 1) (k : ℕ) :
    |localCoeff e t k| ≤ ((k + 3).choose 3 : ℝ) := by
  obtain ⟨s, hcard, hs, hk, -⟩ := local_data he ht
  have h := rootPS_coeff_multichoose s hs k
  rw [← hk, hcard, Complex.norm_real, Real.norm_eq_abs,
    show (4 : ℕ) = 3 + 1 from rfl, multichoose_eq_choose] at h
  exact h

/-- (13.3): `|A_j(t) - A_j(t')| ≤ 2 binom(j+7, 7) |t - t'|`, from
`1/Q_t - 1/Q_{t'} = (t - t')(X + eX^3) / (Q_t Q_{t'})`. -/
theorem lc_lip {e t t' : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (j : ℕ) : |localCoeff e t j - localCoeff e t' j| ≤ 2 * ((j + 7).choose 7 : ℝ) * |t - t'| := by
  obtain ⟨s, hcard, hs, -, hA, -⟩ := local_data he ht
  obtain ⟨s', hcard', hs', -, hA', -⟩ := local_data he ht'
  set R := rootPS (s + s') with hR
  have hRc : Multiset.card (s + s') = 7 + 1 := by rw [Multiset.card_add, hcard, hcard']
  have hRb : ∀ i, i ≤ j → ‖PowerSeries.coeff i R‖ ≤ ((j + 7).choose 7 : ℝ) := by
    intro i hi
    have h := rootPS_coeff_multichoose (s + s') (fun β hβ => by
      rcases Multiset.mem_add.1 hβ with h | h
      · exact hs β h
      · exact hs' β h) i
    rw [hRc, multichoose_eq_choose] at h
    refine h.trans ?_
    exact_mod_cast Nat.choose_le_choose 7 (by omega)
  have h1 := Aser_mul_Pser e t
  have h2 := Aser_mul_Pser e t'
  -- `A - A' = A A' (Q' - Q) = (t - t') R (X + eX^3)`
  have hdiff : Aser e t - Aser e t' =
      PowerSeries.C ((t : ℂ) - t') *
        (R * PowerSeries.X ^ 1 + PowerSeries.C (e : ℂ) * (R * PowerSeries.X ^ 3)) := by
    have hR' : R = Aser e t * Aser e t' := by rw [hR, rootPS_add, hA, hA']
    have h' : Aser e t - Aser e t' = Aser e t * Aser e t' * (Pser e t' - Pser e t) := by
      linear_combination (-(Aser e t)) * h2 + Aser e t' * h1
    rw [h', hR']
    simp only [Pser, map_sub, map_mul]
    ring
  have hj := congrArg (PowerSeries.coeff j) hdiff
  rw [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow', map_sub, Aser, Aser,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hj
  have hn : |localCoeff e t j - localCoeff e t' j| =
      ‖((t : ℂ) - t') * ((if 1 ≤ j then PowerSeries.coeff (j - 1) R else 0) +
        (e : ℂ) * (if 3 ≤ j then PowerSeries.coeff (j - 3) R else 0))‖ := by
    rw [← hj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hn, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hb1 : ‖(if 1 ≤ j then PowerSeries.coeff (j - 1) R else 0)‖ ≤ ((j + 7).choose 7 : ℝ) := by
    split_ifs
    · exact hRb _ (by omega)
    · rw [norm_zero]; positivity
  have hb3 : ‖(if 3 ≤ j then PowerSeries.coeff (j - 3) R else 0)‖ ≤ ((j + 7).choose 7 : ℝ) := by
    split_ifs
    · exact hRb _ (by omega)
    · rw [norm_zero]; positivity
  have he1 : ‖(e : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact sign_abs_le he
  have hsum : ‖(if 1 ≤ j then PowerSeries.coeff (j - 1) R else 0) +
      (e : ℂ) * (if 3 ≤ j then PowerSeries.coeff (j - 3) R else 0)‖ ≤
      2 * ((j + 7).choose 7 : ℝ) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul he1 hb3 (norm_nonneg _) zero_le_one
    linarith
  have h0 := abs_nonneg (t - t')
  nlinarith [mul_le_mul_of_nonneg_left hsum h0]

/-- The local Euler factor: `∑_k A_k(t) x^k = Q_{t,e}(x)^{-1}` for `|x| < 1`. -/
theorem lc_hasSum {e t : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (ht : |t| ≤ 1) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun k => (localCoeff e t k : ℂ) * x ^ k)
      (1 - (t : ℂ) * x - (e : ℂ) * (t : ℂ) * x ^ 3 + (e : ℂ) * x ^ 4)⁻¹ := by
  obtain ⟨s, -, hs, hk, -, hP⟩ := local_data he ht
  rw [hP x, ← Multiset.prod_map_inv]
  simp_rw [hk]
  exact (rootPS_hasSum s hs hx).2

/-- (S5) locally: `log Q_{t,e}(x)^{-1} = ∑_{j ≥ 1} b(j) x^j` with `|b(j)| ≤ 4`, `b(1) = t`. -/
theorem local_log {e t : ℝ} (he : e = -1 ∨ e = 0 ∨ e = 1) (ht : |t| ≤ 1) :
    ∃ b : ℕ → ℂ, b 1 = t ∧ (∀ j : ℕ, 0 < j → ‖b j‖ ≤ 4) ∧
      ∀ x : ℂ, ‖x‖ < 1 → ∃ l : ℂ, HasSum (fun j : ℕ => b (j + 1) * x ^ (j + 1)) l ∧
        Complex.exp l = (1 - (t : ℂ) * x - (e : ℂ) * (t : ℂ) * x ^ 3 + (e : ℂ) * x ^ 4)⁻¹ := by
  obtain ⟨s, hcard, hs, hk, -, hP⟩ := local_data he ht
  refine ⟨fun j => (s.map fun β => β ^ j / (j : ℂ)).sum, ?_, fun j hj => ?_, fun x hx => ?_⟩
  · have h := (rootPS_coeff_zero_one s).2
    rw [← hk, lc_one] at h
    simp [h]
  · refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have hle : ∀ y ∈ s.map ((fun z : ℂ => ‖z‖) ∘ fun β => β ^ j / (j : ℂ)), y ≤ 1 := by
      intro y hy
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hy
      have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      simp only [Function.comp_apply, norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_one_of_le₀ ((pow_le_one₀ (norm_nonneg _) (hs β hβ)).trans hj') (by positivity)
    refine (Multiset.sum_le_card_nsmul _ _ hle).trans ?_
    simp [hcard]
  · obtain ⟨h1, h2⟩ := rootPS_log s hs hx
    refine ⟨_, ?_, by rw [h2, Multiset.prod_map_inv, ← hP x]⟩
    convert h1 using 1
    funext j
    rw [← Multiset.sum_map_mul_right]
    congr 1
    apply Multiset.map_congr rfl
    intro β _
    push_cast
    ring

end EulerAux
end SF
