import SelbergFPRS.Params
import SelbergFPRS.Inputs
import SelbergFPRS.Bessel
import SelbergFPRS.Dop
import SelbergFPRS.Kernel

/-!
# Linear module, part 1: generic facts, the kernel, densities, the operator `K`

`Lk Y x y` is the kernel `L_x(y)` of (5.2) cut off to `y > 0`. `Kin Y z` and `Kd Y g` are `K`
applied to an input and to a density (§5, (5.2)). `Dbd g A` records the two parts of the norm
(5.4) of a density, both bounded by `A`.

The constant: `C = 1010000 · C_K` with `C_K` from `kernel_bound`.
-/

noncomputable section
open Real Filter MeasureTheory Set

namespace SF.Lin

/-! ### Generic facts on series of functions -/

section generic
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem aesm_tsum {F : ℕ → α → ℝ} (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hpt : ∀ᵐ a ∂μ, Summable fun i => F i a) :
    AEStronglyMeasurable (fun a => ∑' i, F i a) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n a => ∑ i ∈ Finset.range n, F i a)
    (fun n => by
      simpa only [Finset.sum_fn] using Finset.aestronglyMeasurable_sum (Finset.range n) fun i _ => hF i)
    (by filter_upwards [hpt] with a ha; exact ha.hasSum.tendsto_sum_nat)

theorem measurable_tsum_of {F : ℕ → α → ℝ} (hF : ∀ i, Measurable (F i))
    (hpt : ∀ a, Summable fun i => F i a) : Measurable fun a => ∑' i, F i a :=
  measurable_of_tendsto_metrizable (f := fun n a => ∑ i ∈ Finset.range n, F i a)
    (fun n => Finset.measurable_sum _ fun i _ => hF i)
    (tendsto_pi_nhds.2 fun a => (hpt a).hasSum.tendsto_sum_nat)

theorem integrable_tsum_of {F : ℕ → α → ℝ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) (hpt : ∀ᵐ a ∂μ, Summable fun i => F i a) :
    Integrable (fun a => ∑' i, F i a) μ := by
  refine ⟨aesm_tsum (fun i => (hF i).1) hpt, ?_⟩
  have h1 : ∀ i, ∫⁻ a, ‖F i a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
    intro i
    rw [ofReal_integral_eq_lintegral_ofReal (hF i).norm
      (Eventually.of_forall fun a => norm_nonneg _)]
    congr 1; funext a; exact (ofReal_norm _).symm
  have key : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum (fun i => (hF i).1.enorm)]
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun a => norm_nonneg _) hs]
    exact ENNReal.ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) key
  filter_upwards [hpt] with a ha
  have hn : Summable fun i => ‖F i a‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_iff.mpr ha
  calc ‖∑' i, F i a‖ₑ = ENNReal.ofReal ‖∑' i, F i a‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (∑' i, ‖F i a‖) := ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hn)
    _ = ∑' i, ENNReal.ofReal ‖F i a‖ := ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg _) hn
    _ = ∑' i, ‖F i a‖ₑ := by simp_rw [ofReal_norm]

end generic

/-- A sum over a finset of nonnegative terms only grows if the support is moved into `t`. -/
theorem sum_le_sum_of_supp {s t : Finset ℕ} {F : ℕ → ℝ} (hF : ∀ i, 0 ≤ F i)
    (h : ∀ i ∈ s, F i ≠ 0 → i ∈ t) : ∑ i ∈ s, F i ≤ ∑ i ∈ t, F i := by
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hF i)
  intro i hi
  rw [Finset.mem_filter] at hi
  exact h i hi.1 hi.2

/-! ### Powers of `y` -/

theorem rpow_cancel {y : ℝ} (hy : 0 < y) : y ^ (κ - 1) * y ^ (1 - κ) = 1 := by
  rw [← rpow_add hy]; simp

theorem le_of_rpow_mul_le {y a b : ℝ} (hy : 0 < y) (h : y ^ (1 - κ) * a ≤ b) :
    a ≤ b * y ^ (κ - 1) := by
  calc a = y ^ (κ - 1) * (y ^ (1 - κ) * a) := by rw [← mul_assoc, rpow_cancel hy, one_mul]
    _ ≤ y ^ (κ - 1) * b := mul_le_mul_of_nonneg_left h (rpow_nonneg hy.le _)
    _ = b * y ^ (κ - 1) := mul_comm _ _

theorem rpow_mul_rpow_le {y a b : ℝ} (hy : 0 < y) (h : a ≤ b * y ^ (κ - 1)) :
    y ^ (1 - κ) * a ≤ b := by
  calc y ^ (1 - κ) * a ≤ y ^ (1 - κ) * (b * y ^ (κ - 1)) :=
        mul_le_mul_of_nonneg_left h (rpow_nonneg hy.le _)
    _ = b * (y ^ (κ - 1) * y ^ (1 - κ)) := by ring
    _ = b := by rw [rpow_cancel hy, mul_one]

theorem negk_mul_eq {y : ℝ} (hy : 0 < y) : y ^ (-κ) * y ^ (κ - 1) = y ^ (-1 : ℝ) := by
  rw [← rpow_add hy]; congr 1; ring

/-! ### The conditions "for `Y` large" -/

/-- The facts used for one large `Y`: the conclusions of `kernel_bound` and `Dw_props`. -/
structure Good (Y : ℕ) (CK : ℝ) : Prop where
  one_le : 1 ≤ Y
  ck : 0 < CK
  kb1 : ∀ x : ℝ, 0 < x →
    IntegrableOn (fun y => y ^ (-κ) * |Lx Y x y|) (Set.Ioi 0) ∧
    BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|)
  kb2 : ∀ z : ℕ → ℝ, InBounded z →
    Summable (fun n : ℕ => |z n| * Lstar Y n) ∧
    ∑' n : ℕ, |z n| * Lstar Y n ≤ CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z
  kb3 : ∀ f : ℝ → ℝ, DensOK f →
    IntegrableOn (fun x => |f x| * Lstar Y x) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), |f x| * Lstar Y x ≤ CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * dnorm f
  small : CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) ≤ 1 / 4
  dw : ∀ x : ℝ, (Y : ℝ) ≤ x →
    x ^ θ₁ ≤ hl x ∧ hl x ≤ x ^ θ₂ ∧ 101 * hl x ≤ x ∧
    (∀ p : ℕ, Dw Y x p ≠ 0 → p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 101 * hl x) ∧
    Dapp Y x (fun _ => 1) = 1 ∧
    Dapp Y x (fun p => (p : ℝ)) = x ∧
    ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p| ≤ 101 / 99 ∧
    (∀ p : ℕ, |Dw Y x p| ≤ 100 / 99 * Real.log x / (99 / 100 * hl x)) ∧
    (∀ p : ℕ, x + hl x < p → |Dw Y x p| ≤ 1 / 99 * Real.log x / (99 / 100 * hl x))

variable {Y : ℕ} {CK : ℝ}

theorem Good.Ypos (hG : Good Y CK) : (0 : ℝ) < Y := by
  have := hG.one_le; exact_mod_cast this

theorem Good.eps_nonneg (hG : Good Y CK) : 0 ≤ CK * (Y : ℝ) ^ (-(249 / 250 : ℝ)) :=
  mul_nonneg hG.ck.le (rpow_nonneg (Nat.cast_nonneg _) _)

/-! ### The kernel -/

/-- The kernel `L_x(y)` cut off to `y > 0`. -/
def Lk (Y : ℕ) (x y : ℝ) : ℝ := if 0 < y then Lx Y x y else 0

theorem Lk_of_pos {x y : ℝ} (hy : 0 < y) : Lk Y x y = Lx Y x y := if_pos hy

theorem Lk_of_nonpos {x y : ℝ} (hy : y ≤ 0) : Lk Y x y = 0 := if_neg (not_lt.mpr hy)

theorem Lx_of_nonpos {x y : ℝ} (hx : x ≤ 0) : Lx Y x y = 0 := by
  unfold Lx; rw [if_pos hx]

theorem Lk_measurable (Y : ℕ) : Measurable (Function.uncurry (Lk Y)) := by
  have h : Function.uncurry (Lk Y) =
      fun q : ℝ × ℝ => if 0 < q.2 then Function.uncurry (Lx Y) q else 0 := by
    funext q; rfl
  rw [h]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (Lx_measurable Y)
    measurable_const

theorem Lk_meas_y (Y : ℕ) (x : ℝ) : Measurable fun y => Lk Y x y :=
  (Lk_measurable Y).comp (measurable_const.prodMk measurable_id)

theorem Lk_meas_x (Y : ℕ) (y : ℝ) : Measurable fun x => Lk Y x y :=
  (Lk_measurable Y).comp (measurable_id.prodMk measurable_const)

theorem Lx_bdd (hG : Good Y CK) (x : ℝ) :
    BddAbove (Set.range fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|) := by
  rcases le_or_gt x 0 with hx | hx
  · refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    simp [Lx_of_nonpos hx]
  · exact (hG.kb1 x hx).2

theorem Lx_int (hG : Good Y CK) (x : ℝ) :
    IntegrableOn (fun y => y ^ (-κ) * |Lx Y x y|) (Set.Ioi 0) := by
  rcases le_or_gt x 0 with hx | hx
  · simp only [Lx_of_nonpos hx, abs_zero, mul_zero]; exact integrableOn_zero
  · exact (hG.kb1 x hx).1

theorem Lk_int (hG : Good Y CK) (x : ℝ) :
    IntegrableOn (fun y => y ^ (-κ) * |Lk Y x y|) (Set.Ioi 0) :=
  (Lx_int hG x).congr_fun (fun y (hy : 0 < y) => by simp only [Lk_of_pos hy]) measurableSet_Ioi

theorem sup_part_nonneg (hG : Good Y CK) (x : ℝ) :
    0 ≤ ⨆ y : Set.Ioi (0 : ℝ), (y : ℝ) ^ (1 - κ) * |Lx Y x y| :=
  le_trans (mul_nonneg (rpow_nonneg zero_le_one _) (abs_nonneg _))
    (le_ciSup (f := fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|) (Lx_bdd hG x)
      ⟨1, show (0 : ℝ) < 1 from one_pos⟩)

theorem int_part_nonneg (x : ℝ) : 0 ≤ ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lx Y x y| :=
  setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) =>
    mul_nonneg (rpow_nonneg hy.le _) (abs_nonneg _)

theorem Lstar_sup (hG : Good Y CK) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    y ^ (1 - κ) * |Lx Y x y| ≤ Lstar Y x := by
  have h1 : y ^ (1 - κ) * |Lx Y x y| ≤ ⨆ y : Set.Ioi (0 : ℝ), (y : ℝ) ^ (1 - κ) * |Lx Y x y| :=
    le_ciSup (f := fun y : Set.Ioi (0 : ℝ) => (y : ℝ) ^ (1 - κ) * |Lx Y x y|) (Lx_bdd hG x) ⟨y, hy⟩
  have h2 := int_part_nonneg (Y := Y) x
  unfold Lstar; linarith

theorem Lstar_int (hG : Good Y CK) (x : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lx Y x y| ≤ Lstar Y x := by
  have := sup_part_nonneg hG x
  unfold Lstar; linarith

theorem Lstar_int' (hG : Good Y CK) (x : ℝ) :
    ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lk Y x y| ≤ Lstar Y x := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y (hy : 0 < y) => by
    simp only [Lk_of_pos hy] : EqOn (fun y => y ^ (-κ) * |Lk Y x y|)
      (fun y => y ^ (-κ) * |Lx Y x y|) (Set.Ioi 0))]
  exact Lstar_int hG x

theorem Lstar_nonneg (hG : Good Y CK) (x : ℝ) : 0 ≤ Lstar Y x :=
  le_trans (mul_nonneg (rpow_nonneg zero_le_one _) (abs_nonneg _)) (Lstar_sup hG x one_pos)

/-- `|L_x(y)| ≤ ‖L_x‖_* y^{κ-1}`. -/
theorem Lk_pt (hG : Good Y CK) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    |Lk Y x y| ≤ Lstar Y x * y ^ (κ - 1) := by
  rw [Lk_of_pos hy]; exact le_of_rpow_mul_le hy (Lstar_sup hG x hy)

/-! ### Densities -/

/-- Both parts of the norm (5.4) of `g` are at most `A`. -/
structure Dbd (g : ℝ → ℝ) (A : ℝ) : Prop where
  meas : Measurable g
  int : IntegrableOn (fun y => y ^ (-κ) * |g y|) (Set.Ioi 0)
  intle : ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |g y| ≤ A
  sup : ∀ y : ℝ, 0 < y → y ^ (1 - κ) * |g y| ≤ A

namespace Dbd
variable {g : ℝ → ℝ} {A : ℝ}

theorem nonneg (h : Dbd g A) : 0 ≤ A :=
  le_trans (mul_nonneg (rpow_nonneg zero_le_one _) (abs_nonneg _)) (h.sup 1 one_pos)

theorem densOK (h : Dbd g A) : DensOK g :=
  ⟨h.meas, h.int, ⟨A, by rintro _ ⟨y, hy, rfl⟩; exact h.sup y hy⟩⟩

theorem dnorm_le (h : Dbd g A) : dnorm g ≤ 2 * A := by
  have : sSup ((fun y => y ^ (1 - κ) * |g y|) '' Set.Ioi 0) ≤ A :=
    csSup_le (nonempty_Ioi.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h.sup y hy)
  unfold dnorm; linarith [h.intle]

theorem pt (h : Dbd g A) {y : ℝ} (hy : 0 < y) : |g y| ≤ A * y ^ (κ - 1) :=
  le_of_rpow_mul_le hy (h.sup y hy)

theorem mono (h : Dbd g A) {A' : ℝ} (hA : A ≤ A') : Dbd g A' :=
  ⟨h.meas, h.int, h.intle.trans hA, fun y hy => (h.sup y hy).trans hA⟩

end Dbd

/-! ### The operator `K` -/

/-- `K z(y) = ∑ z_n L_n(y)` for an input `z`. -/
def Kin (Y : ℕ) (z : ℕ → ℝ) (y : ℝ) : ℝ := ∑' n : ℕ, z n * Lk Y n y

/-- `K g(y) = ∫_{x>0} g(x) L_x(y) dx` for a density `g`. -/
def Kd (Y : ℕ) (g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), g x * Lk Y x y

/-- `∑ |z_n| ‖L_n‖_*`. -/
def Ain (Y : ℕ) (z : ℕ → ℝ) : ℝ := ∑' n : ℕ, |z n| * Lstar Y n

/-- `∫ |g(x)| ‖L_x‖_* dx`. -/
def Ad (Y : ℕ) (g : ℝ → ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), |g x| * Lstar Y x

theorem Kin_nonpos (z : ℕ → ℝ) {y : ℝ} (hy : y ≤ 0) : Kin Y z y = 0 := by
  simp [Kin, Lk_of_nonpos hy]

theorem Kd_nonpos (g : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) : Kd Y g y = 0 := by
  simp [Kd, Lk_of_nonpos hy]

section Kin
variable {z : ℕ → ℝ}

theorem Ain_nonneg (z : ℕ → ℝ) (hG : Good Y CK) : 0 ≤ Ain Y z :=
  tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (Lstar_nonneg hG _)

theorem Kin_term_le (hG : Good Y CK) (n : ℕ) {y : ℝ} (hy : 0 < y) :
    |z n * Lk Y n y| ≤ |z n| * Lstar Y n * y ^ (κ - 1) := by
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Lk_pt hG n hy) (abs_nonneg _)

theorem Kin_summable (hG : Good Y CK) (hz : InBounded z) (y : ℝ) :
    Summable fun n : ℕ => z n * Lk Y n y := by
  rcases le_or_gt y 0 with hy | hy
  · simp only [Lk_of_nonpos hy, mul_zero]; exact summable_zero
  · refine Summable.of_norm_bounded ((hG.kb2 z hz).1.mul_right (y ^ (κ - 1))) (fun n => ?_)
    rw [Real.norm_eq_abs]; exact Kin_term_le hG n hy

theorem Kin_abs_le (hG : Good Y CK) (hz : InBounded z) {y : ℝ} (hy : 0 < y) :
    |Kin Y z y| ≤ Ain Y z * y ^ (κ - 1) := by
  have hs := Kin_summable hG hz y
  have hs' : Summable fun n => ‖z n * Lk Y n y‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_iff.mpr hs
  calc |Kin Y z y| = ‖∑' n, z n * Lk Y n y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' n, ‖z n * Lk Y n y‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ ∑' n, |z n| * Lstar Y n * y ^ (κ - 1) := by
        refine Summable.tsum_le_tsum (fun n => ?_) hs' ((hG.kb2 z hz).1.mul_right _)
        rw [Real.norm_eq_abs]; exact Kin_term_le hG n hy
    _ = Ain Y z * y ^ (κ - 1) := by rw [tsum_mul_right]; rfl

theorem Kin_meas (hG : Good Y CK) (hz : InBounded z) : Measurable (Kin Y z) :=
  measurable_tsum_of (fun n => measurable_const.mul (Lk_meas_y Y n)) (Kin_summable hG hz)

/-- `K z` is a density with both parts of its norm at most `∑ |z_n| ‖L_n‖_*`. -/
theorem Kin_dbd (hG : Good Y CK) (hz : InBounded z) : Dbd (Kin Y z) (Ain Y z) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  set F : ℕ → ℝ → ℝ := fun n y => |z n| * (y ^ (-κ) * |Lk Y n y|)
  have hFi : ∀ n, Integrable (F n) μ := fun n => (Lk_int hG n).const_mul _
  have hFn : ∀ n, ∫ y, ‖F n y‖ ∂μ ≤ |z n| * Lstar Y n := by
    intro n
    have e : ∫ y, ‖F n y‖ ∂μ = |z n| * ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lk Y n y| := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
      simp only [F, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (rpow_nonneg hy.le _)
        (abs_nonneg _)))]
    rw [e]; exact mul_le_mul_of_nonneg_left (Lstar_int' hG n) (abs_nonneg _)
  have hsum : Summable fun n => ∫ y, ‖F n y‖ ∂μ :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) hFn
      (hG.kb2 z hz).1
  have hpt : ∀ᵐ y ∂μ, Summable fun n => F n y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_)
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (mul_nonneg (rpow_nonneg hy.le _) (abs_nonneg _)))
      (fun n => ?_) ((hG.kb2 z hz).1.mul_right (y ^ (-κ) * y ^ (κ - 1)))
    simp only [F]
    calc |z n| * (y ^ (-κ) * |Lk Y n y|) ≤ |z n| * (y ^ (-κ) * (Lstar Y n * y ^ (κ - 1))) := by
          gcongr; exact Lk_pt hG n hy
      _ = |z n| * Lstar Y n * (y ^ (-κ) * y ^ (κ - 1)) := by ring
  have hB := integrable_tsum_of hFi hsum hpt
  have hle : ∀ᵐ y ∂μ, ‖y ^ (-κ) * |Kin Y z y|‖ ≤ ∑' n, F n y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_)
    have hs := Kin_summable hG hz y
    have hs' : Summable fun n => ‖z n * Lk Y n y‖ := by
      simpa only [Real.norm_eq_abs] using summable_abs_iff.mpr hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hy.le _) (abs_nonneg _))]
    calc y ^ (-κ) * |Kin Y z y| ≤ y ^ (-κ) * ∑' n, ‖z n * Lk Y n y‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hy.le _)
          rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs'
      _ = ∑' n, F n y := by
          rw [← tsum_mul_left]; congr 1; funext n
          simp only [F, Real.norm_eq_abs, abs_mul]; ring
  have hmeas : AEStronglyMeasurable (fun y => y ^ (-κ) * |Kin Y z y|) μ :=
    ((measurable_id.pow_const _).mul (Kin_meas hG hz).abs).aestronglyMeasurable
  have hint : Integrable (fun y => y ^ (-κ) * |Kin Y z y|) μ := hB.mono' hmeas hle
  refine ⟨Kin_meas hG hz, hint, ?_, fun y hy => rpow_mul_rpow_le hy (Kin_abs_le hG hz hy)⟩
  calc ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Kin Y z y| ≤ ∫ y, ∑' n, F n y ∂μ :=
        integral_mono_ae hint hB (hle.mono fun y hy => (le_abs_self _).trans hy)
    _ = ∑' n, ∫ y, F n y ∂μ := (integral_tsum_of_summable_integral_norm hFi hsum).symm
    _ ≤ ∑' n, |z n| * Lstar Y n := by
        refine Summable.tsum_le_tsum (fun n => (le_abs_self _).trans
          ((abs_integral_le_integral_abs).trans ?_)) ?_ (hG.kb2 z hz).1
        · simpa only [Real.norm_eq_abs] using hFn n
        · exact Summable.of_norm_bounded hsum (fun n => by
            rw [Real.norm_eq_abs]
            exact (abs_integral_le_integral_abs).trans (le_of_eq (by simp only [Real.norm_eq_abs])))

end Kin

section Kd
variable {g : ℝ → ℝ}

theorem Ad_nonneg (hG : Good Y CK) (g : ℝ → ℝ) : 0 ≤ Ad Y g :=
  setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (abs_nonneg _) (Lstar_nonneg hG _)

theorem Kd_int (hG : Good Y CK) (hg : Measurable g)
    (hgi : IntegrableOn (fun x => |g x| * Lstar Y x) (Set.Ioi 0)) (y : ℝ) :
    IntegrableOn (fun x => g x * Lk Y x y) (Set.Ioi 0) := by
  rcases le_or_gt y 0 with hy | hy
  · simp only [Lk_of_nonpos hy, mul_zero]; exact integrableOn_zero
  · refine (hgi.mul_const (y ^ (κ - 1))).mono' (hg.mul (Lk_meas_x Y y)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Lk_pt hG x hy) (abs_nonneg _)

theorem Kd_abs_le (hG : Good Y CK) (hg : Measurable g)
    (hgi : IntegrableOn (fun x => |g x| * Lstar Y x) (Set.Ioi 0)) {y : ℝ} (hy : 0 < y) :
    ∫ x in Set.Ioi (0 : ℝ), |g x * Lk Y x y| ≤ Ad Y g * y ^ (κ - 1) := by
  rw [Ad, ← integral_mul_const]
  refine integral_mono (Kd_int hG hg hgi y).abs (hgi.mul_const _) (fun x => ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Lk_pt hG x hy) (abs_nonneg _)

/-- Fubini's theorem applies to `g(x) L_x(y) w(y)` when `|w(y)| ≤ c y^{-κ}`. -/
theorem prod_int (hG : Good Y CK) (hg : Measurable g)
    (hgi : IntegrableOn (fun x => |g x| * Lstar Y x) (Set.Ioi 0)) {w : ℝ → ℝ} (hw : Measurable w)
    {c : ℝ} (hc : 0 ≤ c) (hwb : ∀ y : ℝ, 0 < y → |w y| ≤ c * y ^ (-κ)) :
    Integrable (fun q : ℝ × ℝ => g q.1 * Lk Y q.1 q.2 * w q.2)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hm : Measurable fun q : ℝ × ℝ => g q.1 * Lk Y q.1 q.2 * w q.2 :=
    ((hg.comp measurable_fst).mul (Lk_measurable Y)).mul (hw.comp measurable_snd)
  have hsec : ∀ x, Integrable (fun y => g x * Lk Y x y * w y) μ := by
    intro x
    refine ((Lk_int hG x).const_mul (|g x| * c)).mono'
      ((measurable_const.mul (Lk_meas_y Y x)).mul hw).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |g x| * |Lk Y x y| * |w y| ≤ |g x| * |Lk Y x y| * (c * y ^ (-κ)) :=
          mul_le_mul_of_nonneg_left (hwb y hy) (by positivity)
      _ = |g x| * c * (y ^ (-κ) * |Lk Y x y|) := by ring
  have hsecle : ∀ x, ∫ y, ‖g x * Lk Y x y * w y‖ ∂μ ≤ c * (|g x| * Lstar Y x) := by
    intro x
    calc ∫ y, ‖g x * Lk Y x y * w y‖ ∂μ ≤ ∫ y, |g x| * c * (y ^ (-κ) * |Lk Y x y|) ∂μ := by
          refine integral_mono_ae (hsec x).norm ((Lk_int hG x).const_mul _)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_))
          show ‖g x * Lk Y x y * w y‖ ≤ |g x| * c * (y ^ (-κ) * |Lk Y x y|)
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |g x| * |Lk Y x y| * |w y| ≤ |g x| * |Lk Y x y| * (c * y ^ (-κ)) :=
                mul_le_mul_of_nonneg_left (hwb y hy) (by positivity)
            _ = |g x| * c * (y ^ (-κ) * |Lk Y x y|) := by ring
      _ = |g x| * c * ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lk Y x y| := integral_const_mul _ _
      _ ≤ |g x| * c * Lstar Y x :=
          mul_le_mul_of_nonneg_left (Lstar_int' hG x) (mul_nonneg (abs_nonneg _) hc)
      _ = c * (|g x| * Lstar Y x) := by ring
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hsec, ?_⟩
  refine (hgi.const_mul c).mono' hm.norm.aestronglyMeasurable.integral_prod_right'
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  exact hsecle x

theorem Kd_meas (g : ℝ → ℝ) (hg : Measurable g) : Measurable (Kd Y g) := by
  have h : StronglyMeasurable (Function.uncurry fun x y => g x * Lk Y x y) :=
    ((hg.comp measurable_fst).mul (Lk_measurable Y)).stronglyMeasurable
  exact (h.integral_prod_left (μ := volume.restrict (Set.Ioi (0 : ℝ)))).measurable

/-- `K g` is a density with both parts of its norm at most `∫ |g(x)| ‖L_x‖_* dx`. -/
theorem Kd_dbd (hG : Good Y CK) (hg : Measurable g)
    (hgi : IntegrableOn (fun x => |g x| * Lstar Y x) (Set.Ioi 0)) : Dbd (Kd Y g) (Ad Y g) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hP := (prod_int hG hg hgi (Measurable.pow_const measurable_id (-κ) :
    Measurable fun y : ℝ => y ^ (-κ)) zero_le_one
    (fun y hy => by
      show |y ^ (-κ)| ≤ 1 * y ^ (-κ)
      rw [one_mul, abs_of_nonneg (rpow_nonneg hy.le _)])).abs
  have hR : Integrable (fun y => ∫ x, |g x * Lk Y x y * y ^ (-κ)| ∂μ) μ :=
    hP.integral_prod_right
  have hle : ∀ᵐ y ∂μ, ‖y ^ (-κ) * |Kd Y g y|‖ ≤ ∫ x, |g x * Lk Y x y * y ^ (-κ)| ∂μ := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (rpow_nonneg hy.le _) (abs_nonneg _))]
    calc y ^ (-κ) * |Kd Y g y| ≤ y ^ (-κ) * ∫ x, |g x * Lk Y x y| ∂μ :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (rpow_nonneg hy.le _)
      _ = ∫ x, |g x * Lk Y x y * y ^ (-κ)| ∂μ := by
          rw [← integral_const_mul]; congr 1; funext x
          rw [abs_mul _ (y ^ (-κ)), abs_of_nonneg (rpow_nonneg hy.le _)]; ring
  have hmeas : AEStronglyMeasurable (fun y => y ^ (-κ) * |Kd Y g y|) μ :=
    ((measurable_id.pow_const _).mul (Kd_meas g hg).abs).aestronglyMeasurable
  have hint : Integrable (fun y => y ^ (-κ) * |Kd Y g y|) μ := hR.mono' hmeas hle
  refine ⟨Kd_meas g hg, hint, ?_, fun y hy => rpow_mul_rpow_le hy ?_⟩
  · calc ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Kd Y g y|
        ≤ ∫ y, ∫ x, |g x * Lk Y x y * y ^ (-κ)| ∂μ ∂μ :=
          integral_mono_ae hint hR (hle.mono fun y hy => (le_abs_self _).trans hy)
      _ = ∫ x, ∫ y, |g x * Lk Y x y * y ^ (-κ)| ∂μ ∂μ :=
          (integral_integral_swap (f := fun x y => |g x * Lk Y x y * y ^ (-κ)|) hP).symm
      _ ≤ ∫ x, |g x| * Lstar Y x ∂μ := by
          refine integral_mono hP.integral_prod_left hgi (fun x => ?_)
          calc ∫ y, |g x * Lk Y x y * y ^ (-κ)| ∂μ
              = |g x| * ∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lk Y x y| := by
                rw [← integral_const_mul]
                refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg hy.le _)]; ring
            _ ≤ |g x| * Lstar Y x := mul_le_mul_of_nonneg_left (Lstar_int' hG x) (abs_nonneg _)
  · calc |Kd Y g y| ≤ ∫ x, |g x * Lk Y x y| ∂μ := abs_integral_le_integral_abs
      _ ≤ Ad Y g * y ^ (κ - 1) := Kd_abs_le hG hg hgi hy

end Kd

end SF.Lin
