import SelbergFPRS.Params
import SelbergFPRS.FPRSAxioms

/-!
# The duplication formula (13.8) and `Λ_χ = 4√2 Λ`

`Γ_ℝ(s) Γ_ℝ(s+1) Γ_ℂ(s+½) = 4√2 (16π²)^{-s} Γ(2s)` (13.8), from Legendre's duplication formula
(Mathlib's `Complex.Gamma_mul_Gamma_add_half`) applied at `s/2` and at `s`; with
`N^{1/2} = 2^{2k+4} = 16 Y² = 16B` this gives `N^{s/2} Γ_ℝ(s) Γ_ℝ(s+1) Γ_ℂ(s+½) = 4√2 (B/π²)^s Γ(2s)`,
where `(B/π²)^s = q^{-2s}`, `q = π/Y`.
-/

noncomputable section
open Complex

namespace SF
namespace FPRSAux

/-- `x^w = exp(w log x)` for `x > 0`. -/
theorem cpow_eq_exp {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'), Complex.ofReal_log hx.le]

theorem ofReal_eq_exp {x : ℝ} (hx : 0 < x) : (x : ℂ) = Complex.exp (Real.log x : ℂ) := by
  rw [← Complex.ofReal_exp, Real.exp_log hx]

/-- The constant of (13.8) together with `N^{s/2}`: everything except `Γ(2s)`. -/
theorem const_eq (k : ℕ) (s : ℂ) :
    ((2 ^ (4 * k + 8) : ℕ) : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-s / 2) *
      (Real.pi : ℂ) ^ (-(s + 1) / 2) * (2 : ℂ) ^ (1 - s) * (2 : ℂ) ^ (1 - 2 * s) *
      (2 * (Real.pi : ℂ)) ^ (-(s + 1 / 2)) * (2 * (Real.pi : ℂ)) =
    ((4 * Real.sqrt 2 : ℝ) : ℂ) * ((qY (2 ^ k) : ℝ) : ℂ) ^ (-(2 * s)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hπ := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hN : (0 : ℝ) < 2 ^ (4 * k + 8) := by positivity
  have hq : (0 : ℝ) < qY (2 ^ k) := qY_pos (by positivity)
  have eN : ((2 ^ (4 * k + 8) : ℕ) : ℂ) = (((2 : ℝ) ^ (4 * k + 8) : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have e2π : ((2 : ℝ) : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have e4 : ((4 * Real.sqrt 2 : ℝ) : ℂ) = Complex.exp ((Real.log 2 : ℂ) * (5 / 2)) := by
    have : 4 * Real.sqrt 2 = Real.exp (Real.log 2 * (5 / 2)) := by
      rw [← Real.rpow_def_of_pos h2, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
        Real.rpow_add h2, Real.sqrt_eq_rpow]
      norm_num
    rw [this, Complex.ofReal_exp]
    push_cast
    ring_nf
  have lq : Real.log (qY (2 ^ k)) = Real.log Real.pi - k * Real.log 2 := by
    rw [qY, Real.log_div hπ.ne' (by positivity), Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [eN, e4]
  rw [e2, e2π]
  simp only [cpow_eq_exp h2, cpow_eq_exp hπ, cpow_eq_exp h2π, cpow_eq_exp hN, cpow_eq_exp hq]
  rw [ofReal_eq_exp h2π]
  simp only [← Complex.exp_add]
  congr 1
  rw [lq, Real.log_pow, Real.log_mul h2.ne' hπ.ne']
  push_cast
  ring

/-- (13.8) with `N^{s/2}`: `N^{s/2} Γ_ℝ(s) Γ_ℝ(s+1) Γ_ℂ(s+½) = 4√2 q^{-2s} Γ(2s)`. -/
theorem gammaFactor_eq (k : ℕ) (s : ℂ) :
    ((2 ^ (4 * k + 8) : ℕ) : ℂ) ^ (s / 2) * (FPRS.GammaR s * FPRS.GammaR (s + 1)) *
      FPRS.GammaC (s + 1 / 2) =
    ((4 * Real.sqrt 2 : ℝ) : ℂ) * ((qY (2 ^ k) : ℝ) : ℂ) ^ (-(2 * s)) * Complex.Gamma (2 * s) := by
  unfold FPRS.GammaR FPRS.GammaC
  have hπ := Real.pi_pos
  -- the duplication formula at `s/2` and at `s`
  have e1 : Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2) =
      Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (s + 1) / 2 = s / 2 + 1 / 2 by ring, Complex.Gamma_mul_Gamma_add_half,
      show 2 * (s / 2) = s by ring]
  have e2 := Complex.Gamma_mul_Gamma_add_half s
  have hsq : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hπ.le]
  rw [← const_eq k s]
  set A := ((2 ^ (4 * k + 8) : ℕ) : ℂ) ^ (s / 2)
  set P1 := (Real.pi : ℂ) ^ (-s / 2)
  set P2 := (Real.pi : ℂ) ^ (-(s + 1) / 2)
  set T := (2 * (Real.pi : ℂ)) ^ (-(s + 1 / 2))
  calc A * (P1 * Complex.Gamma (s / 2) * (P2 * Complex.Gamma ((s + 1) / 2))) *
        (2 * T * Complex.Gamma (s + 1 / 2))
      = A * P1 * P2 * 2 * T * (Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2)) *
          Complex.Gamma (s + 1 / 2) := by ring
    _ = A * P1 * P2 * 2 * T * (2 : ℂ) ^ (1 - s) * (Real.sqrt Real.pi : ℂ) *
          (Complex.Gamma s * Complex.Gamma (s + 1 / 2)) := by rw [e1]; ring
    _ = A * P1 * P2 * (2 : ℂ) ^ (1 - s) * (2 : ℂ) ^ (1 - 2 * s) * T *
          (2 * ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ))) * Complex.Gamma (2 * s) := by
        rw [e2]; ring
    _ = _ := by rw [hsq]

end FPRSAux
end SF
