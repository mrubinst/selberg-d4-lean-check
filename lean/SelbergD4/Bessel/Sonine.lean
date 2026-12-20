import Mathlib
import SelbergOrthogonality.Bessel

/-!
# Sharp decay of `J(k, u)` by Sonine's energy argument (Lemma 2.1 of selberg-d4.tex; copied from the degree-10 project)

We work with Gu–Iskander's entire function `J k u = ∑ (-u)^m / (m! Γ(k+m))`, for which
`J_ν(x) = (x/2)^ν J(ν+1, x²/4)`. The classical bound `|J_ν(x)| ≪ x^{-1/2}` becomes
`|J(k,u)| ≪ u^{-s}` with `s = (2k-1)/4`, for `u` large.

`f = J k` solves `u f'' + k f' + f = 0` (from `J_recurrence`). The function `g = u^s f` solves
`u g'' + g'/2 + (1 - μ/u) g = 0` with `μ = (2k-1)(2k-3)/16`, and Sonine's energy
`E = g² + u² g'² / (u - μ)` satisfies `E' = -μ u g'² / (u - μ)² ≤ 0` for `u > μ`. In terms of `f`,
since `u^{1-s} g' = u f' + s f = s J k u - u J(k+1) u`,
`E = u^{2s} (f² + (s f + u f')² / (u - μ))`.
-/

noncomputable section
open Real Filter Set

namespace SD4.BesselAux

open Selberg

/-- `s = (2k-1)/4`. -/
def sk (k : ℝ) : ℝ := (2 * k - 1) / 4

/-- `μ = (2k-1)(2k-3)/16`. -/
def mk (k : ℝ) : ℝ := (2 * k - 1) * (2 * k - 3) / 16

/-- Sonine's energy, written in terms of `f = J k` and `f' = -J (k+1)`. -/
def sonine (k u : ℝ) : ℝ :=
  u ^ (2 * sk k) * (J k u ^ 2 + (sk k * J k u - u * J (k + 1) u) ^ 2 / (u - mk k))

/-- `(s f + u f')' = (k - s - 1) J(k+1) - J k`, using the recurrence. -/
theorem hasDerivAt_h (s : ℝ) {k : ℝ} (hk : 0 < k) (u : ℝ) :
    HasDerivAt (fun y => s * J k y - y * J (k + 1) y) ((k - s - 1) * J (k + 1) u - J k u) u := by
  have h := ((J_deriv hk u).const_mul s).sub
    ((hasDerivAt_id' u).mul (J_deriv (show 0 < k + 1 by linarith) u))
  refine h.congr_deriv ?_
  linear_combination (-1 : ℝ) * J_recurrence hk u

theorem sonine_hasDerivAt {k u : ℝ} (hk : 0 < k) (hu : 0 < u) (hum : u ≠ mk k) :
    HasDerivAt (sonine k)
      (-(mk k) * u ^ (2 * sk k - 1) * (sk k * J k u - u * J (k + 1) u) ^ 2 / (u - mk k) ^ 2) u := by
  have hP : HasDerivAt (fun y : ℝ => y ^ (2 * sk k)) (2 * sk k * u ^ (2 * sk k - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hf : HasDerivAt (J k) (-J (k + 1) u) u := J_deriv hk u
  have hh := hasDerivAt_h (sk k) hk u
  have hd : HasDerivAt (fun y : ℝ => y - mk k) 1 u := (hasDerivAt_id' u).sub_const _
  have hdne : u - mk k ≠ 0 := sub_ne_zero.mpr hum
  have hE := hP.mul ((hf.fun_pow 2).add ((hh.fun_pow 2).div hd hdne))
  refine hE.congr_deriv ?_
  simp only [Pi.add_apply, Pi.div_apply]
  have hPQ : u ^ (2 * sk k) = u ^ (2 * sk k - 1) * u := by
    rw [rpow_sub_one hu.ne']; field_simp
  -- Eliminate `k`, `μ` and `u` in favour of `s = sk k` and `d = u - μ`; then it is an identity.
  have hks : k = 2 * sk k + 1 / 2 := by unfold sk; ring
  have hmu : mk k = sk k * (sk k - 1 / 2) := by unfold sk mk; ring
  rw [hPQ, hmu]
  rw [hmu] at hdne
  generalize J k u = a
  generalize J (k + 1) u = b
  generalize u ^ (2 * sk k - 1) = Q
  generalize sk k = s at hks hdne ⊢
  rw [hks]
  generalize hd : u - s * (s - 1 / 2) = d at hdne ⊢
  rw [show u = d + s * (s - 1 / 2) by linarith]
  field_simp
  ring

theorem mk_nonneg {k : ℝ} (hk : 3 / 2 ≤ k) : 0 ≤ mk k := by
  unfold mk
  have h1 : 0 ≤ 2 * k - 1 := by linarith
  have h2 : 0 ≤ 2 * k - 3 := by linarith
  positivity

theorem sonine_antitoneOn {k : ℝ} (hk : 3 / 2 ≤ k) : AntitoneOn (sonine k) (Ici (mk k + 1)) := by
  have hm := mk_nonneg hk
  have hder : ∀ u ∈ Ici (mk k + 1), HasDerivAt (sonine k)
      (-(mk k) * u ^ (2 * sk k - 1) * (sk k * J k u - u * J (k + 1) u) ^ 2 / (u - mk k) ^ 2) u :=
    fun u hu => sonine_hasDerivAt (by linarith) (by linarith [mem_Ici.mp hu])
      (by linarith [mem_Ici.mp hu])
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact fun u hu => (hder u hu).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    exact fun u hu => (hder u (mem_Ici_of_Ioi hu)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro u hu
    rw [(hder u (mem_Ici_of_Ioi hu)).deriv]
    have hu' : 0 < u := by linarith [mem_Ioi.mp hu]
    have hQ : 0 ≤ u ^ (2 * sk k - 1) := rpow_nonneg hu'.le _
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) hQ) (sq_nonneg _)

/-- Sharp decay: `|J(k,u)| ≤ C u^{-(2k-1)/4}` for `u ≥ μ + 1` (the bound `|J_ν(x)| ≪ x^{-1/2}`). -/
theorem J_sharp {k : ℝ} (hk : 3 / 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, mk k + 1 ≤ u → |J k u| ≤ C * u ^ (-sk k) := by
  have hm := mk_nonneg hk
  refine ⟨√(sonine k (mk k + 1)), sqrt_nonneg _, fun u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hd : 0 < u - mk k := by linarith
  have hP : 0 < u ^ (2 * sk k) := rpow_pos_of_pos hu0 _
  have h1 : u ^ (2 * sk k) * J k u ^ 2 ≤ sonine k (mk k + 1) := by
    calc u ^ (2 * sk k) * J k u ^ 2 ≤ sonine k u := by
          unfold sonine
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hd.le)) hP.le
      _ ≤ sonine k (mk k + 1) := sonine_antitoneOn hk (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
  have hE0 : 0 ≤ sonine k (mk k + 1) := le_trans (by positivity) h1
  have hpow : (u ^ (-sk k)) ^ 2 = (u ^ (2 * sk k))⁻¹ := by
    rw [← rpow_natCast, ← rpow_mul hu0.le, ← rpow_neg hu0.le]
    congr 1; push_cast; ring
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, sq_sqrt hE0, hpow, ← div_eq_mul_inv, le_div_iff₀ hP]
  linarith

end SD4.BesselAux
