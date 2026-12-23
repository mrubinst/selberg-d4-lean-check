import SelbergFPRS.Params
import SelbergFPRS.Euler
import SelbergFPRS.Statement
import SelbergFPRS.FPRS.Local
import SelbergFPRS.FPRS.Gamma
import SelbergFPRS.FPRS.Mellin

/-!
# The axioms of Farmer, Pitale, Ryan and Schmidt: Theorem 1.5 (ii), §13.4

Module **FPRS**. Uses the Euler interface (`selberg_of_theta`, `localCoeff_hasSum`,
`localPoly_factor`, `eulerCoeff_*`, `eta_*`) and Gu–Iskander's continuation of the theta function.
Paper: `../selberg-d4.tex` §13.4 (the duplication formula (13.8), Axioms 1–5, the parity (13.9)),
with (9.4)–(9.6) for the integral representation of `Λ` used for Axiom 2a.
-/

noncomputable section
open Real Filter
open scoped ComplexConjugate

namespace SF

open FPRSAux

/-- Theorem 1.5 (ii): if `Y = 2^k`, `|c_p| ≤ 1` for all `p`, `c_2 = 0`, and the theta relation (9.1)
holds for `a(c)`, then `F = ∑ a(c)(n) n^{-s}`, continued by `gY`, satisfies the FPRS axioms with no
poles, local polynomials `Q_{c_p,χ(p)}`, conductor `2^{4k+8}`, signature `(2,1)`, `μ = (0,1)`,
`ν = 1/2`, sign `1` and central character `χ₋₄` mod `2^{4k+8}`. -/
theorem fprs_of_theta (k : ℕ) (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (hc2 : c 2 = 0)
    (hθ : ∀ t : ℝ, 0 < t →
      thetaSum (2 ^ k) (eulerCoeff c) t = t ^ (-(2 : ℝ)) * thetaSum (2 ^ k) (eulerCoeff c) (1 / t)) :
    ∃ χ : DirichletCharacter ℂ (2 ^ (4 * k + 8)),
      (∀ n : ℕ, χ (n : ZMod (2 ^ (4 * k + 8))) = (ZMod.χ₄ (n : ZMod 4) : ℂ)) ∧
      FPRS.SatisfiesWith (toCoeff (eulerCoeff c)) (gY (2 ^ k) (eulerCoeff c))
        { N := 2 ^ (4 * k + 8), hN := Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero),
          d₁ := 2, d₂ := 1, μ := ![0, 1], ν := ![1 / 2], ε := 1, χ := χ,
          F := fun p => Qpoly (c p) (ZMod.χ₄ (p : ZMod 4) : ℂ) } ∅ := by
  classical
  -- the data: `Y = 2^k`, `a = a(c)`, `q = π/Y`, `Θ = theta a 2 q`
  set Y : ℕ := 2 ^ k with hYdef
  have hY : 0 < Y := by positivity
  set a := toCoeff (eulerCoeff c) with ha
  obtain ⟨hSel, hcont, hloc⟩ := selberg_of_theta Y hY c hc hθ
  have hram : Selberg.Ramanujan a := hSel.2.1
  have hq := qY_pos hY
  set θ := Selberg.theta a 2 (qY Y) with hθdef
  have hsym : Selberg.ThetaSymmetry θ 2 := theta_symmetry Y _ (eulerCoeff_zero c) hθ
  have hconv := theta_mellinConvergent hram two_pos hq hsym
  have hMR := Selberg.mellin_entire_reflect two_pos
    (Selberg.theta_continuous hram two_pos hq) (Selberg.theta_decay hram two_pos hq) hsym
  have hdiff : Differentiable ℂ (mellin θ) := hMR.1
  have hrefl : ∀ z : ℂ, mellin θ (((2 : ℝ) : ℂ) - z) = mellin θ z := hMR.2
  have hmul := ec_isMultiplicative c
  -- `Λ_χ = 4√2 Λ`, `Λ(s) = ∫_0^∞ t^{2s-1} Θ(t) dt` (9.5), (13.8)
  set K : ℝ := 4 * Real.sqrt 2 with hK
  set Λ : ℂ → ℂ := fun s => (K : ℂ) * mellin θ (2 * s) with hΛ
  -- Axiom 1: absolute convergence and the entire continuation `gY`
  have hser : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ gY Y (eulerCoeff c) s = LSeries a s := by
    intro s hs
    have h := hcont.series s hs
    simp only [pow_zero, div_one] at h
    exact ⟨h.LSeriesSummable, h.LSeries_eq.symm⟩
  refine ⟨chiN k, chiN_apply k, Λ, ⟨hser, by simp, hcont.entire.differentiableOn, by simp⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, 3, ?_, ?_⟩⟩
  -- Axiom 2: `Λ_χ = N^{s/2} Γ_ℝ(s) Γ_ℝ(s+1) Γ_ℂ(s+½) F(s)`, by (13.8)
  · intro s hreg _
    have h0 : ∀ n : ℕ, s ≠ -(2 * n : ℂ) := fun n => by simpa using hreg.1 0 n
    have h1 : ∀ n : ℕ, s + 1 ≠ -(2 * n : ℂ) := fun n => by simpa using hreg.1 1 n
    have hh : ∀ n : ℕ, s + 1 / 2 ≠ -(n : ℂ) := fun n => by simpa using hreg.2 0 n
    have hG : Complex.Gamma (2 * s) ≠ 0 := by
      refine Complex.Gamma_ne_zero fun m hm => ?_
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
      · obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
        · exact h0 i (by push_cast at hm ⊢; linear_combination hm / 2)
        · exact h1 i (by push_cast at hm ⊢; linear_combination hm / 2)
      · exact hh j (by push_cast at hm ⊢; linear_combination hm / 2)
    have hq' : ((qY Y : ℝ) : ℂ) ^ (2 * s) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
    simp only [FPRS.Data.gammaFactor, Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    rw [gammaFactor_eq k s]
    simp only [hΛ, gY, Selberg.continuation, Complex.ofReal_ofNat, Complex.cpow_neg]
    field_simp
    rw [← hYdef, mul_div_assoc, div_self hq', mul_one]
  · exact ((hdiff.comp (differentiable_id.const_mul 2)).const_mul _).differentiableOn
  -- Axiom 2a: bounded in vertical strips
  · intro σ₁ σ₂ δ _
    obtain ⟨C, hC⟩ := mellin_strip_bound hconv (2 * σ₁) (2 * σ₂)
    refine ⟨K * C, fun s hs1 hs2 _ => ?_⟩
    have hre : (2 * s).re = 2 * s.re := by simp
    have hK0 : 0 ≤ K := by positivity
    simp only [hΛ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK0]
    exact mul_le_mul_of_nonneg_left (hC _ (by rw [hre]; linarith) (by rw [hre]; linarith)) hK0
  -- Axiom 2b: `Λ(s) = conj Λ(1 - conj s)`, sign `1` (real coefficients and `Λ(s) = Λ(1-s)`)
  · intro s _
    have e : (2 : ℂ) * (1 - conj s) = ((2 : ℝ) : ℂ) - 2 * conj s := by push_cast; ring
    have hc : mellin θ (2 * conj s) = conj (mellin θ (2 * s)) := by
      rw [show (2 : ℂ) * conj s = conj (2 * s) by rw [map_mul, map_ofNat]]
      exact Selberg.mellin_conj_real (Selberg.theta_conj (toCoeff_conj _) 2 (qY Y)) _
    simp only [hΛ]
    rw [e, hrefl, hc, one_mul, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  -- Axiom 3: the Euler product, `F_p(0) = 1`, the degrees
  · intro s hs
    have hx : ∀ p : ℕ, p.Prime → ‖(p : ℂ) ^ (-s)‖ < 1 := by
      intro p hp
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
    have H := euler_hasProd hmul.map_one (fun h => hmul.map_mul_of_coprime h) (hser s hs).1
      (fun p => ((Qpoly (c p) (ZMod.χ₄ (p : ZMod 4) : ℂ)).eval ((p : ℂ) ^ (-s)))⁻¹)
      (fun p hp => by
        rw [Qpoly_eval, ← eta_cast]
        convert hloc p hp _ (hx p hp) using 2)
    rw [← (hser s hs).2] at H
    exact H
  · intro p _
    exact Qpoly_coeff_zero _ _
  · intro p hp
    rw [prime_dvd_N hp]
    refine ⟨fun h2 => ?_, fun h2 => ?_⟩
    · show (Qpoly _ _).natDegree = 2 + 2 * 1
      rcases chi4_odd_prime hp h2 with h | h <;> rw [Qpoly_natDegree (by simp [h])]
    · subst h2
      show (Qpoly _ _).natDegree < 2 + 2 * 1
      rw [hc2, chi4_two]
      simp [Qpoly_zero_zero]
  -- Axiom 4: Selberg and Ramanujan bounds
  · intro j
    fin_cases j <;> simp
  · intro j
    fin_cases j
    exact ⟨1, le_rfl, by norm_num⟩
  · intro p hp
    by_cases h2 : p = 2
    · subst h2
      refine ⟨0, ?_, by simp, fun h => absurd (dvd_pow_self 2 (by omega)) h, fun _ => ⟨0, by simp, ?_⟩⟩
      · show Qpoly _ _ = _
        rw [hc2, chi4_two]
        simp [Qpoly_zero_zero]
      · show _ + (Qpoly _ _).natDegree ≤ 2 + 2 * 1
        rw [hc2, chi4_two]
        simp [Qpoly_zero_zero]
    · obtain ⟨α, hα1, hαQ⟩ := localPoly_factor (eta_odd_prime hp h2) (hc p)
      refine ⟨Finset.univ.val.map α, ?_, ?_, ?_, fun h => absurd ((prime_dvd_N hp k).mp h) h2⟩
      · show Qpoly _ _ = _
        rw [Multiset.map_map]
        change _ = ∏ j, (fun z => 1 - Polynomial.C z * Polynomial.X) (α j)
        refine Polynomial.funext fun x => ?_
        rw [Qpoly_eval, Polynomial.eval_prod, ← eta_cast]
        simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        rw [← hαQ x]
      · intro z hz
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
        exact norm_ne_zero_iff.mp (by rw [hα1 j]; exact one_ne_zero)
      · intro _ z hz
        obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
        exact hα1 j
  -- Axiom 5: the central character `χ₋₄` mod `N`
  · intro p hp
    refine ⟨?_, ?_, ?_⟩
    · show (Qpoly _ _).coeff 1 = _
      rw [Qpoly_coeff_one, ha, toCoeff_of_ne _ hp.ne_zero]
      have h := eulerCoeff_prime_pow c hp 1
      rw [pow_one, localCoeff_one] at h
      rw [h]
    · exact Qpoly_natDegree_le _ _
    · show (Qpoly _ _).coeff (2 + 2 * 1) = (-1) ^ (2 + 2 * 1) * chiN k _
      rw [chiN_apply, show 2 + 2 * 1 = 4 by norm_num, Qpoly_coeff_four]
      norm_num
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
    norm_num
  · show chiN k (-1) = _
    rw [chiN_neg_one]
    norm_num

end SF
