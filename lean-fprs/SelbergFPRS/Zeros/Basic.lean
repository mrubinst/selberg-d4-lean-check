import SelbergFPRS.Params
import SelbergFPRS.Dop

/-!
# Zeros, basic facts: the pair `Δ_x G_t`, gamma integrals, measurability

`Del Y x t = G_t(x) - D_x G_t` is the pair of §10.1 for the Gaussian. Below `Y` it is just
`G_t(x)`, since `D_x = 0` there (4.4).
-/

noncomputable section
open Real MeasureTheory Set Filter

namespace SF.Zeros

/-- `Δ_x G_t = G_t(x) - D_x G_t` (§10.1). -/
def Del (Y : ℕ) (x t : ℝ) : ℝ := Gt Y t x - Dapp Y x (fun p => Gt Y t p)

theorem Hfun_eq (Y : ℕ) (z : ℕ → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Hfun Y z f t = (∑' n : ℕ, z n * Del Y n t) - ∫ x in Ioi (0 : ℝ), f x * Del Y x t := rfl

theorem Dw_below {Y : ℕ} {x : ℝ} (hx : x < Y) (p : ℕ) : Dw Y x p = 0 := by
  simp [Dw, hx]

theorem Dapp_below {Y : ℕ} {x : ℝ} (hx : x < Y) (φ : ℕ → ℝ) : Dapp Y x φ = 0 := by
  simp [Dapp, Dw_below hx]

theorem Del_below {Y : ℕ} {x : ℝ} (hx : x < Y) (t : ℝ) : Del Y x t = Gt Y t x := by
  simp [Del, Dapp_below hx]

theorem Gt_eq (Y : ℕ) (t u : ℝ) : Gt Y t u = exp (-(qY Y * t) * √u) := by
  unfold Gt qY; ring_nf

theorem Gt_pos (Y : ℕ) (t u : ℝ) : 0 < Gt Y t u := exp_pos _

/-! ### Gamma integrals -/

theorem gamma_integrableOn {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => t ^ (α - 1) * exp (-(x * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := α - 1) (p := 1) (b := x)
    (by linarith) one_pos hx
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [rpow_one, neg_mul]

theorem gamma_integral {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), t ^ (α - 1) * exp (-(x * t)) = Gamma α * x ^ (-α) := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi hα hx, one_div, inv_rpow hx.le, rpow_neg hx.le,
    mul_comm]

/-- `λ^{-α}` with `λ = q √x`. -/
theorem lam_rpow {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (α : ℝ) :
    (q * √x) ^ (-α) = q ^ (-α) * x ^ (-α / 2) := by
  rw [mul_rpow hq.le (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_mul hx.le]
  ring_nf

/-! ### Measurability -/

theorem thE_measurable : Measurable thE := by
  unfold thE
  exact Measurable.ite ordinary_measurable measurable_const measurable_const

theorem hl_measurable : Measurable hl := by
  unfold hl
  exact measurable_id.pow thE_measurable

theorem Gt_measurable (Y : ℕ) : Measurable fun p : ℝ × ℝ => Gt Y p.2 p.1 := by
  unfold Gt
  fun_prop

/-- Joint measurability of `(x, t) ↦ D_x G_t`: on each set where `⌊x + 101 h⌋ = m` it is a
finite sum. -/
theorem Dapp_measurable (Y : ℕ) :
    Measurable fun p : ℝ × ℝ => Dapp Y p.1 (fun n => Gt Y p.2 n) := by
  let Φ : (ℝ × ℝ) × ℕ → ℝ := fun r =>
    ∑ n ∈ Finset.range (r.2 + 1), Dw Y r.1.1 n * Gt Y r.1.2 n
  have hΦ : Measurable Φ := measurable_from_prod_countable_left fun m => by
    show Measurable fun x : ℝ × ℝ => ∑ n ∈ Finset.range (m + 1), Dw Y x.1 n * Gt Y x.2 n
    refine Finset.measurable_sum (Finset.range (m + 1)) fun n _ => ?_
    refine ((Dw_measurable Y n).comp measurable_fst).mul ?_
    unfold Gt
    fun_prop
  have hN : Measurable fun x : ℝ => ⌊x + 101 * hl x⌋₊ :=
    Nat.measurable_floor.comp ((measurable_id (α := ℝ)).add (hl_measurable.const_mul 101))
  exact hΦ.comp (measurable_id.prodMk (hN.comp measurable_fst))

theorem Del_measurable (Y : ℕ) : Measurable fun p : ℝ × ℝ => Del Y p.1 p.2 :=
  (Gt_measurable Y).sub (Dapp_measurable Y)

theorem Del_measurable_t (Y : ℕ) (x : ℝ) : Measurable fun t : ℝ => Del Y x t :=
  (Del_measurable Y).comp (measurable_const.prodMk measurable_id)

end SF.Zeros
