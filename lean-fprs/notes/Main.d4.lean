import SelbergFPRS.Statement
import SelbergFPRS.Primes
import SelbergFPRS.Euler
import SelbergFPRS.Linear
import SelbergFPRS.Contract
import SelbergFPRS.Zeros

/-! # Assembly of Theorem 1.2 (i)–(iv) from the modules -/

noncomputable section
open Real Filter

namespace SF

theorem main : MainStatement := by
  rintro ⟨hS, hBT, hSh⟩
  obtain ⟨C, -, hT⟩ := correction_exists hS
  obtain ⟨δ, hδ0, hδ, hfix⟩ := fixed_point hBT hSh C
  obtain ⟨C₀, -, hmass⟩ := mass_bound
  obtain ⟨Y, ⟨T, hTY⟩, hfixY, hzero, hplant, hmassY, hdiag, hblock, hY⟩ :=
    (hT.and (hfix.and ((real_zero C δ hδ0 hδ).and ((plant_small δ hδ0).and (hmass.and
      (diag_bounded.and (block_mem.and (eventually_gt_atTop 0)))))))).exists
  obtain ⟨c, hc, hTc⟩ := hfixY T hTY
  have hpl : ∀ q, |cPlant Y q| ≤ δ := hplant
  obtain ⟨-, -, hzin, -⟩ := hmassY δ hδ0 hδ c hc hpl
  have hz0 : zIn Y c 0 = 0 := by
    have hc0 : c 0 = 0 := by
      by_contra h
      exact Nat.not_prime_zero (hc.1 0 h).1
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
  obtain ⟨hSel, hCont, hEuler⟩ := selberg_of_theta Y hY (cTot Y c) hct1 htheta
  obtain ⟨σ, h1, h2, h3⟩ := hzero T hTY c hc hpl hTc
  obtain ⟨hD, hne⟩ := hdiag δ hδ0 hδ c hc hpl
  refine ⟨toCoeff (eulerCoeff (cTot Y c)), archY hY, gY Y (eulerCoeff (cTot Y c)), hSel, ?_,
    hCont, ?_, fun p hp => ⟨cTot Y c p, (hct p).trans hδ, hEuler p hp⟩, hD, hne, σ, h1, h2, h3⟩
  · simp only [archY, Selberg.arch_degree]; norm_num
  · intro n
    change (if n = 0 then (0 : ℂ) else ((eulerCoeff (cTot Y c) n : ℝ) : ℂ)).im = 0
    split_ifs <;> simp

end SF

#print axioms SF.main
