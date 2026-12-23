import SelbergFPRS.Statement
import SelbergFPRS.Primes
import SelbergFPRS.Euler
import SelbergFPRS.Linear
import SelbergFPRS.Contract
import SelbergFPRS.Zeros
import SelbergFPRS.FPRS

/-! # Assembly of Theorem 1.5 (i)–(iii) from the modules

As for Theorem 1.2 (`../lean_d4/SelbergD4/Main.lean`), with the large parameter taken of the form
`Y = 2^k`, so that the conductor is `256 Y^4 = 2^{4k+8}`. -/

noncomputable section
open Real Filter

namespace SF

theorem main : MainStatement := by
  rintro ⟨hS, hBT, hSh⟩
  obtain ⟨C, -, hT⟩ := correction_exists hS
  obtain ⟨δ, hδ0, hδ, hfix⟩ := fixed_point hBT hSh C
  obtain ⟨C₀, -, hmass⟩ := mass_bound
  have hev := hT.and (hfix.and ((real_zero C δ hδ0 hδ).and ((plant_small δ hδ0).and (hmass.and
      (diag_bounded.and (block_mem.and ((eventually_gt_atTop 2).and
        (Pr_tendsto.eventually_ge_atTop 2))))))))
  -- take `Y = 2^k`
  obtain ⟨k, ⟨T, hTY⟩, hfixY, hzero, hplant, hmassY, hdiag, hblock, hY2, hPr⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2)).eventually hev).exists
  set Y : ℕ := 2 ^ k with hYdef
  have hY : 0 < Y := by omega
  obtain ⟨c, hc, hTc⟩ := hfixY T hTY
  have hpl : ∀ q, |cPlant Y q| ≤ δ := hplant
  obtain ⟨-, -, hzin, -⟩ := hmassY δ hδ0 hδ c hc hpl
  have hc0 : c 0 = 0 := by
    by_contra h
    exact Nat.not_prime_zero (hc.1 0 h).1
  have hz0 : zIn Y c 0 = 0 := by
    simp [zIn, hc0, eulerCoeff_zero]
  -- `a = z(c) + T z(c)`
  have hfun : eulerCoeff (cTot Y c) = fun n => zIn Y c n + T (zIn Y c) n := by
    funext n
    rw [hTc n]
    simp [zIn]
  have htheta : ∀ t : ℝ, 0 < t → thetaSum Y (eulerCoeff (cTot Y c)) t =
      t ^ (-(2 : ℝ)) * thetaSum Y (eulerCoeff (cTot Y c)) (1 / t) := by
    intro t ht
    rw [hfun]
    exact hTY.theta _ hzin hz0 t ht
  -- `|c_p| ≤ δ` at every prime: the block lies below `Y`, the variable primes above it
  have hct : ∀ n, |cTot Y c n| ≤ δ := by
    intro n
    by_cases hn : n ∈ block Y
    · have hcn : c n = 0 := by
        by_contra h
        exact absurd (hc.1 n h).2 (not_lt.mpr (hblock n hn).2.2.2.le)
      simp only [cTot, hcn, add_zero]
      exact hpl n
    · have : cPlant Y n = 0 := by simp [cPlant, hn]
      simp only [cTot, this, zero_add]
      exact hc.2.2.1 n
  have hct1 : ∀ n, |cTot Y c n| ≤ 1 := fun n => (hct n).trans (hδ.trans (by norm_num))
  -- `c_2 = 0`: `2` is not in the block (its primes exceed `P ≥ 2`) and `2 ≤ Y`
  have hc2 : cTot Y c 2 = 0 := by
    have hb : 2 ∉ block Y := fun h => by
      have := (hblock 2 h).2.1
      push_cast at this
      linarith
    have hc2' : c 2 = 0 := by
      by_contra h
      exact absurd (hc.1 2 h).2 (not_lt.mpr hY2.le)
    simp [cTot, cPlant, hb, hc2']
  obtain ⟨hSel, hCont, hEuler⟩ := selberg_of_theta Y hY (cTot Y c) hct1 htheta
  obtain ⟨σ, h1, h2, h3⟩ := hzero T hTY c hc hpl hTc
  obtain ⟨-, hne⟩ := hdiag δ hδ0 hδ c hc hpl
  obtain ⟨χ, hχ, hF⟩ := fprs_of_theta k (cTot Y c) hct1 hc2 htheta
  -- `eta p` is `χ₄(p)` as a complex number
  have heta : ∀ p : ℕ, ((eta p : ℝ) : ℂ) = (ZMod.χ₄ (p : ZMod 4) : ℂ) := by
    intro p; simp [eta]
  refine ⟨toCoeff (eulerCoeff (cTot Y c)), archY hY, gY Y (eulerCoeff (cTot Y c)), cTot Y c, k, χ,
    hSel, ?_, hCont, ?_, hc2, fun p hp => ⟨(hct p).trans hδ, fun x hx => ?_⟩, hne, hχ, hF,
    σ, h1, h2, h3⟩
  · simp only [archY, Selberg.arch_degree]; norm_num
  · intro n
    change (if n = 0 then (0 : ℂ) else ((eulerCoeff (cTot Y c) n : ℝ) : ℂ)).im = 0
    split_ifs <;> simp
  · have h := hEuler p hp x hx
    rw [heta p] at h
    convert h using 2
    simp only [Qpoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]

end SF

#print axioms SF.main
