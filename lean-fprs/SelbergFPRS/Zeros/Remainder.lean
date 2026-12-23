import SelbergFPRS.Zeros.PairInt

/-!
# The remainder `H(t) - ∑_{n<Y} z_n G_t(n)` and its Mellin integral ((10.9), (10.10))

`H(t) = ∑ z_n Δ_n G_t - ∫ f(x) Δ_x G_t dx`. Below `Y` the atoms give `hlow(t) = ∑_{n<Y} z_n G_t(n)`.
The rest is majorized by `rE(t)`, whose Mellin integral is bounded by Tonelli's theorem and (10.2):
`∫ rE(t) t^{α-1} dt ≤ KG(α) q^{-α} (Y^{κ-α/2-0.98} ‖z‖ + Y^{κ-α/2} ∫ x^{-κ} |f|)`.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal

namespace SF.Zeros

/-- The atoms below `Y`: `∑_{n<Y} z_n G_t(n)`. -/
def hlow (Y : ℕ) (z : ℕ → ℝ) (t : ℝ) : ℝ := ∑ n ∈ Finset.range Y, z n * Gt Y t n

/-- The majorant of the remainder. -/
def rE (Y : ℕ) (z : ℕ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (∑' n : ℕ, ENNReal.ofReal (if Y ≤ n then |z n| * |Del Y n t| else 0)) +
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (|f x| * |Del Y x t|)

theorem measurable_abs' {α : Type*} [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) :
    Measurable fun a => |g a| := continuous_abs.measurable.comp hg

theorem atom_measurable (Y : ℕ) (z : ℕ → ℝ) (n : ℕ) :
    Measurable fun t : ℝ => ENNReal.ofReal (if Y ≤ n then |z n| * |Del Y n t| else 0) := by
  by_cases h : Y ≤ n
  · simp only [if_pos h]
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_abs' (Del_measurable_t Y n)))
  · simp only [if_neg h]
    exact measurable_const

theorem dens_measurable (Y : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × ℝ => ENNReal.ofReal (|f p.1| * |Del Y p.1 p.2|) :=
  ENNReal.measurable_ofReal.comp ((measurable_abs' (hf.comp measurable_fst)).mul
    (measurable_abs' (Del_measurable Y)))

theorem rE_measurable (Y : ℕ) (z : ℕ → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (rE Y z f) :=
  (Measurable.ennreal_tsum fun n => atom_measurable Y z n).add
    ((dens_measurable Y hf).lintegral_prod_left' (μ := volume.restrict (Ioi 0)))

theorem ofReal_setIntegral_le {s : Set ℝ} {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ENNReal.ofReal (∫ x in s, g x) ≤ ∫⁻ x in s, ENNReal.ofReal (g x) := by
  by_cases hi : Integrable g (volume.restrict s)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hg)]
  · rw [integral_undef hi]; simp

/-- Pointwise: `|H(t) - hlow(t)| ≤ rE(t)` for `t > 0`. -/
theorem R_le {Y : ℕ} (hY : GoodY Y) {z : ℕ → ℝ} (hz : WSummable z) (f : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) : ENNReal.ofReal |Hfun Y z f t - hlow Y z t| ≤ rE Y z f t := by
  set g : ℕ → ℝ := fun n => if Y ≤ n then z n * Del Y n t else 0 with hgdef
  have hqt : 0 < qY Y * t := mul_pos hY.qpos ht
  have hgs : Summable fun n => |g n| := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
      (hz.mul_left (2 * K1 / (qY Y * t)))
    simp only [hgdef]
    split_ifs with h
    · rw [abs_mul]
      have h1 := Del_le_pt hY (x := n) (by exact_mod_cast h) ht
      have : 0 ≤ 2 * K1 / (qY Y * t) := by have := K1_pos; positivity
      calc |z n| * |Del Y n t| ≤ |z n| * (2 * K1 / (qY Y * t) * (n : ℝ) ^ (-κ)) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = _ := by ring
    · simp only [abs_zero]
      exact mul_nonneg (by have := K1_pos; positivity)
        (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
  have hgS : Summable g := Summable.of_norm (by simpa [Real.norm_eq_abs] using hgs)
  have hpt : ∀ n, z n * Del Y n t = (if n < Y then z n * Gt Y t n else 0) + g n := by
    intro n
    simp only [hgdef]
    by_cases h : n < Y
    · rw [if_pos h, if_neg (by omega), Del_below (by exact_mod_cast h), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have hfin : Summable fun n => (if n < Y then z n * Gt Y t n else 0) :=
    summable_of_ne_finset_zero (s := Finset.range Y) fun n hn => by
      rw [Finset.mem_range] at hn; simp [hn]
  have hsum : ∑' n : ℕ, z n * Del Y n t = hlow Y z t + ∑' n, g n := by
    rw [tsum_congr hpt, hfin.tsum_add hgS]
    congr 1
    rw [tsum_eq_sum (s := Finset.range Y) fun n hn => by
      rw [Finset.mem_range] at hn; simp [hn]]
    exact Finset.sum_congr rfl fun n hn => by rw [if_pos (Finset.mem_range.1 hn)]
  have hR : Hfun Y z f t - hlow Y z t =
      (∑' n, g n) - ∫ x in Ioi (0 : ℝ), f x * Del Y x t := by
    rw [Hfun_eq, hsum]; ring
  rw [hR]
  have h1 : ENNReal.ofReal |∑' n, g n| ≤
      ∑' n : ℕ, ENNReal.ofReal (if Y ≤ n then |z n| * |Del Y n t| else 0) := by
    calc ENNReal.ofReal |∑' n, g n| ≤ ENNReal.ofReal (∑' n, |g n|) :=
          ENNReal.ofReal_le_ofReal (by
            simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := g)
              (by simpa [Real.norm_eq_abs] using hgs))
      _ = ∑' n, ENNReal.ofReal |g n| := ENNReal.ofReal_tsum_of_nonneg (fun n => abs_nonneg _) hgs
      _ = _ := by
          congr 1; funext n
          simp only [hgdef]
          split_ifs <;> simp [abs_mul]
  have h2 : ENNReal.ofReal |∫ x in Ioi (0 : ℝ), f x * Del Y x t| ≤
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (|f x| * |Del Y x t|) := by
    calc ENNReal.ofReal |∫ x in Ioi (0 : ℝ), f x * Del Y x t|
        ≤ ENNReal.ofReal (∫ x in Ioi (0 : ℝ), |f x| * |Del Y x t|) := by
          apply ENNReal.ofReal_le_ofReal
          have := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
            (fun x => f x * Del Y x t)
          simpa [Real.norm_eq_abs, abs_mul] using this
      _ ≤ _ := ofReal_setIntegral_le fun x => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc ENNReal.ofReal |(∑' n, g n) - ∫ x in Ioi (0 : ℝ), f x * Del Y x t|
      ≤ ENNReal.ofReal (|∑' n, g n| + |∫ x in Ioi (0 : ℝ), f x * Del Y x t|) :=
        ENNReal.ofReal_le_ofReal (abs_sub _ _)
    _ = ENNReal.ofReal |∑' n, g n| + ENNReal.ofReal |∫ x in Ioi (0 : ℝ), f x * Del Y x t| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ rE Y z f t := add_le_add h1 h2

/-- (10.9)–(10.10): the Mellin integral of the majorant. -/
theorem lint_rE_le {Y : ℕ} (hY : GoodY Y) {z : ℕ → ℝ} (hz : WSummable z) {f : ℝ → ℝ}
    (hf : DensOK f) {α : ℝ} (hα : AlphaOK α) :
    ∫⁻ t in Ioi 0, rE Y z f t * ENNReal.ofReal (t ^ (α - 1)) ≤
      ENNReal.ofReal (KG α * qY Y ^ (-α) * ((Y : ℝ) ^ (κ - α / 2 - 49 / 50) * wnorm z +
        (Y : ℝ) ^ (κ - α / 2) * ∫ x in Ioi 0, x ^ (-κ) * |f x|)) := by
  set c := KG α * qY Y ^ (-α) with hc
  have hc0 : 0 ≤ c := mul_nonneg (KG_nonneg hα.pos) (rpow_nonneg hY.qpos.le _)
  set e1 := (Y : ℝ) ^ (κ - α / 2 - 49 / 50)
  set e2 := (Y : ℝ) ^ (κ - α / 2)
  have he1 : 0 ≤ e1 := rpow_nonneg (Nat.cast_nonneg _) _
  have he2 : 0 ≤ e2 := rpow_nonneg (Nat.cast_nonneg _) _
  have hw : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (α - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
  set a : ℕ → ℝ → ℝ≥0∞ := fun n t =>
    ENNReal.ofReal (if Y ≤ n then |z n| * |Del Y n t| else 0) * ENNReal.ofReal (t ^ (α - 1))
  set b : ℝ → ℝ → ℝ≥0∞ := fun x t =>
    ENNReal.ofReal (|f x| * |Del Y x t|) * ENNReal.ofReal (t ^ (α - 1))
  have ha : ∀ n, Measurable (a n) := fun n => (atom_measurable Y z n).mul hw
  have hb : Measurable (Function.uncurry fun t x => b x t) :=
    ((dens_measurable Y hf.1).comp measurable_swap).mul (hw.comp measurable_fst)
  have hsplit : ∀ t, rE Y z f t * ENNReal.ofReal (t ^ (α - 1)) =
      (∑' n, a n t) + ∫⁻ x in Ioi (0 : ℝ), b x t := by
    intro t
    simp only [rE, a, b, add_mul, ENNReal.tsum_mul_right]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hsplit]
  rw [lintegral_add_left (Measurable.ennreal_tsum ha), lintegral_tsum fun n => (ha n).aemeasurable,
    lintegral_lintegral_swap hb.aemeasurable]
  -- atoms above `Y`
  have hA : ∑' n, ∫⁻ t in Ioi 0, a n t ≤ ENNReal.ofReal (c * e1 * wnorm z) := by
    have hn : ∀ n, ∫⁻ t in Ioi 0, a n t ≤ ENNReal.ofReal (c * e1 * (|z n| * (n : ℝ) ^ (-κ))) := by
      intro n
      by_cases h : Y ≤ n
      · have hx : (Y : ℝ) ≤ n := by exact_mod_cast h
        calc ∫⁻ t in Ioi 0, a n t
            = ∫⁻ t in Ioi 0, ENNReal.ofReal |z n| *
                (ENNReal.ofReal |Del Y n t| * ENNReal.ofReal (t ^ (α - 1))) := by
              refine lintegral_congr fun t => ?_
              simp only [a, if_pos h, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
          _ = ENNReal.ofReal |z n| * ∫⁻ t in Ioi 0,
                ENNReal.ofReal |Del Y n t| * ENNReal.ofReal (t ^ (α - 1)) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal |z n| * ENNReal.ofReal (c * (e1 * (n : ℝ) ^ (-κ))) := by
              gcongr; exact lint_Del_w' hY hx hα
          _ = _ := by rw [← ENNReal.ofReal_mul (abs_nonneg _)]; ring_nf
      · have : ∀ t, a n t = 0 := fun t => by simp [a, if_neg h]
        simp only [this, lintegral_zero, zero_le]
    have hs : Summable fun n : ℕ => c * e1 * (|z n| * (n : ℝ) ^ (-κ)) := hz.mul_left _
    calc ∑' n, ∫⁻ t in Ioi 0, a n t
        ≤ ∑' n : ℕ, ENNReal.ofReal (c * e1 * (|z n| * (n : ℝ) ^ (-κ))) := ENNReal.tsum_le_tsum hn
      _ = ENNReal.ofReal (∑' n : ℕ, c * e1 * (|z n| * (n : ℝ) ^ (-κ))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (mul_nonneg hc0 he1)
            (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))) hs).symm
      _ = ENNReal.ofReal (c * e1 * wnorm z) := by rw [tsum_mul_left]; rfl
  -- the density
  have hfi : IntegrableOn (fun x => x ^ (-κ) * |f x|) (Ioi 0) := hf.2.1
  have hB : ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi 0, b x t ≤
      ENNReal.ofReal (c * e2 * ∫ x in Ioi 0, x ^ (-κ) * |f x|) := by
    have hx : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ t in Ioi 0, b x t ≤
        ENNReal.ofReal (c * e2 * (x ^ (-κ) * |f x|)) := by
      intro x hx0
      calc ∫⁻ t in Ioi 0, b x t
          = ∫⁻ t in Ioi 0, ENNReal.ofReal |f x| *
              (ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1))) := by
            refine lintegral_congr fun t => ?_
            simp only [b, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
        _ = ENNReal.ofReal |f x| * ∫⁻ t in Ioi 0,
              ENNReal.ofReal |Del Y x t| * ENNReal.ofReal (t ^ (α - 1)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal |f x| * ENNReal.ofReal (c * (e2 * x ^ (-κ))) := by
            gcongr; exact lint_Del_w hY hx0 hα
        _ = _ := by rw [← ENNReal.ofReal_mul (abs_nonneg _)]; ring_nf
    calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi 0, b x t
        ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (c * e2 * (x ^ (-κ) * |f x|)) :=
          setLIntegral_mono' measurableSet_Ioi hx
      _ = ENNReal.ofReal (∫ x in Ioi (0 : ℝ), c * e2 * (x ^ (-κ) * |f x|)) :=
          (ofReal_integral_eq_lintegral_ofReal (hfi.const_mul _)
            ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx0 =>
              mul_nonneg (mul_nonneg hc0 he2)
                (mul_nonneg (rpow_nonneg (le_of_lt hx0) _) (abs_nonneg _))))).symm
      _ = ENNReal.ofReal (c * e2 * ∫ x in Ioi 0, x ^ (-κ) * |f x|) := by
          rw [integral_const_mul]
  have hW : 0 ≤ wnorm z := tsum_nonneg fun n => mul_nonneg (abs_nonneg _)
    (rpow_nonneg (Nat.cast_nonneg _) _)
  have hD : 0 ≤ ∫ x in Ioi (0 : ℝ), x ^ (-κ) * |f x| :=
    setIntegral_nonneg measurableSet_Ioi fun x hx0 =>
      mul_nonneg (rpow_nonneg (le_of_lt hx0) _) (abs_nonneg _)
  calc (∑' n, ∫⁻ t in Ioi 0, a n t) + ∫⁻ x in Ioi (0 : ℝ), ∫⁻ t in Ioi 0, b x t
      ≤ ENNReal.ofReal (c * e1 * wnorm z) +
          ENNReal.ofReal (c * e2 * ∫ x in Ioi 0, x ^ (-κ) * |f x|) := add_le_add hA hB
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end SF.Zeros
