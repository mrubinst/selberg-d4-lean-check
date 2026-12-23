import SelbergFPRS.Params
import SelbergFPRS.Bessel
import SelbergFPRS.Dop

/-!
# Regularity of the kernel `L_x(y)` (5.2)

Joint measurability in `(x, y)` and continuity in `y`. The sum `D_x J_y` runs over
`Finset.range (⌊x + 101 h⌋₊ + 1)`, a range depending on `x`; we write it as a function of
`((x, y), N)` evaluated at the measurable `ℕ`-valued `N(x) = ⌊x + 101 h⌋₊`.
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF
namespace KernelAux

theorem Jb_continuous : Continuous Jb := Jb_contDiff.continuous

theorem thE_measurable : Measurable thE := by
  unfold thE
  exact Measurable.ite ordinary_measurable measurable_const measurable_const

theorem hl_measurable : Measurable hl := by
  unfold hl
  exact measurable_id.pow thE_measurable

/-- `y ↦ J(2π (a y)^{1/4} / Y)` is continuous. -/
theorem Jy_continuous (Y : ℕ) (a : ℝ) :
    Continuous fun y : ℝ => Jb (2 * π * (a * y) ^ ((1 : ℝ) / 4) / Y) :=
  Jb_continuous.comp ((continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
    (fun _ => Or.inr (by norm_num)))).div_const _)

theorem Lx_measurable' (Y : ℕ) : Measurable (Function.uncurry (Lx Y)) := by
  have hN : Measurable fun x : ℝ => ⌊x + 101 * hl x⌋₊ :=
    (measurable_id.add (measurable_const.mul hl_measurable)).nat_floor
  have hF : Measurable fun q : (ℝ × ℝ) × ℕ => ∑ p ∈ Finset.range (q.2 + 1),
      Dw Y q.1.1 p * Jb (2 * π * ((p : ℝ) * q.1.2) ^ ((1 : ℝ) / 4) / Y) := by
    apply measurable_from_prod_countable_left
    intro N
    dsimp only
    apply Finset.measurable_sum
    intro p _
    exact ((Dw_measurable Y p).comp measurable_fst).mul
      ((Jy_continuous Y p).measurable.comp measurable_snd)
  have hG : Measurable fun q : ℝ × ℝ => ∑ p ∈ Finset.range (⌊q.1 + 101 * hl q.1⌋₊ + 1),
      Dw Y q.1 p * Jb (2 * π * ((p : ℝ) * q.2) ^ ((1 : ℝ) / 4) / Y) :=
    hF.comp (measurable_id.prodMk (hN.comp measurable_fst))
  have hJ : Measurable fun q : ℝ × ℝ => Jb (2 * π * (q.1 * q.2) ^ ((1 : ℝ) / 4) / Y) :=
    Jb_continuous.measurable.comp
      ((measurable_const.mul ((measurable_fst.mul measurable_snd).pow_const _)).div_const _)
  have hfun : Function.uncurry (Lx Y) = fun q : ℝ × ℝ => if q.1 ≤ 0 then 0 else
      (π ^ 2 / 2) / (Y : ℝ) ^ 2 * (Jb (2 * π * (q.1 * q.2) ^ ((1 : ℝ) / 4) / Y) -
        ∑ p ∈ Finset.range (⌊q.1 + 101 * hl q.1⌋₊ + 1),
          Dw Y q.1 p * Jb (2 * π * ((p : ℝ) * q.2) ^ ((1 : ℝ) / 4) / Y)) := by
    funext q
    rfl
  rw [hfun]
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
    (measurable_const.mul (hJ.sub hG))

theorem Lx_continuous (Y : ℕ) (x : ℝ) : Continuous (Lx Y x) := by
  by_cases hx : x ≤ 0
  · have h : Lx Y x = fun _ => 0 := by funext y; simp [Lx, hx]
    rw [h]; exact continuous_const
  · have h : Lx Y x = fun y => (π ^ 2 / 2) / (Y : ℝ) ^ 2 *
        (Jb (2 * π * (x * y) ^ ((1 : ℝ) / 4) / Y) -
          ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1),
            Dw Y x p * Jb (2 * π * ((p : ℝ) * y) ^ ((1 : ℝ) / 4) / Y)) := by
      funext y; simp only [Lx, Dapp, hx, ite_false]
    rw [h]
    exact continuous_const.mul ((Jy_continuous Y x).sub
      (continuous_finsetSum _ fun p _ => continuous_const.mul (Jy_continuous Y p)))

end KernelAux
end SF
