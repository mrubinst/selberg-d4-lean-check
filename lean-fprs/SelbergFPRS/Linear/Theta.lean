import SelbergFPRS.Linear.Series
import SelbergFPRS.Linear.Dpart

/-!
# Linear module, part 4: the Gaussian identity (5.3) and Lemma 6.1

`T z = -D z + D f` (6.2), and `Θ(t) = H(t) + t^{-2} H(1/t)` (6.3).
-/

noncomputable section
open Real Filter MeasureTheory Set

namespace SF.Lin

variable {Y : ℕ} {CK : ℝ}

/-- The correction (6.2): `T z = -D z + D f`, `f = Kz - K²z + ⋯`. -/
def Tc (Y : ℕ) (z : ℕ → ℝ) (n : ℕ) : ℝ :=
  -Dseq Y z n + ∫ x in Set.Ioi (0 : ℝ), fz Y z x * Dw Y x n

/-- The primes that `D_x` can use. -/
abbrev Rg (x : ℝ) : Finset ℕ := Finset.range (⌊x + 101 * hl x⌋₊ + 1)

/-! ### The Gaussian `G_t` -/

/-- A bound for `y^κ G_t(y)`. -/
def Bt (Y : ℕ) (t : ℝ) : ℝ := 1 + 2 / (π * t / Y) ^ 2

theorem Bt_pos (Y : ℕ) (t : ℝ) : 0 < Bt Y t := by unfold Bt; positivity

theorem Gt_eq (Y : ℕ) (t u : ℝ) : Gt Y t u = Real.exp (-(π * t / Y * Real.sqrt u)) := by
  unfold Gt; congr 1; ring

theorem Gt_pos (Y : ℕ) (t u : ℝ) : 0 < Gt Y t u := Real.exp_pos _

theorem Gt_meas (Y : ℕ) (t : ℝ) : Measurable (Gt Y t) :=
  Continuous.measurable (by unfold Gt; fun_prop)

theorem Gt_anti (hY : (0 : ℝ) < Y) {t : ℝ} (ht : 0 ≤ t) {u v : ℝ} (huv : u ≤ v) :
    Gt Y t v ≤ Gt Y t u := by
  rw [Gt_eq, Gt_eq]
  apply Real.exp_le_exp.2
  have h1 := Real.sqrt_le_sqrt huv
  have h2 : 0 ≤ π * t / Y := by positivity
  exact neg_le_neg (mul_le_mul_of_nonneg_left h1 h2)

theorem Gt_bound (hY : (0 : ℝ) < Y) {t : ℝ} (ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    Gt Y t u ≤ Bt Y t * u ^ (-κ) := by
  set a := π * t / Y with ha
  have ha0 : 0 < a := by positivity
  set s := a * Real.sqrt u with hs
  have hs0 : 0 ≤ s := by positivity
  have hsq : s ^ 2 = a ^ 2 * u := by rw [hs, mul_pow, Real.sq_sqrt hu.le]
  have hG : Gt Y t u = Real.exp (-s) := Gt_eq Y t u
  have he : s ^ 2 / 2 ≤ Real.exp s := by
    have := Real.pow_div_factorial_le_exp s hs0 2
    simpa [Nat.factorial] using this
  have h1 : u * Real.exp (-s) ≤ 2 / a ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos s) (by positivity)]
    nlinarith
  have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : u ^ κ ≤ 1 + u := by
    rcases le_or_gt u 1 with h | h
    · have := rpow_le_one hu.le h (by norm_num [κ] : (0 : ℝ) ≤ κ); linarith
    · have := rpow_le_rpow_of_exponent_le h.le (by norm_num [κ] : κ ≤ 1)
      rw [rpow_one] at this; linarith
  have h4 : u ^ κ * Gt Y t u ≤ Bt Y t := by
    rw [hG]
    calc u ^ κ * Real.exp (-s) ≤ (1 + u) * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-s) + u * Real.exp (-s) := by ring
      _ ≤ 1 + 2 / a ^ 2 := add_le_add h2 h1
      _ = Bt Y t := rfl
  have hc : u ^ (-κ) * u ^ κ = 1 := by rw [← rpow_add hu]; simp
  calc Gt Y t u = u ^ (-κ) * (u ^ κ * Gt Y t u) := by rw [← mul_assoc, hc, one_mul]
    _ ≤ u ^ (-κ) * Bt Y t := mul_le_mul_of_nonneg_left h4 (rpow_nonneg hu.le _)
    _ = Bt Y t * u ^ (-κ) := mul_comm _ _

theorem Gt_abs_bound (hY : (0 : ℝ) < Y) {t : ℝ} (ht : 0 < t) {u : ℝ} (hu : 0 < u) :
    |Gt Y t u| ≤ Bt Y t * u ^ (-κ) := by
  rw [abs_of_pos (Gt_pos _ _ _)]; exact Gt_bound hY ht hu

/-! ### The replacement measure `D_x` -/

theorem Dapp_eq_tsum (hG : Good Y CK) (x : ℝ) (φ : ℕ → ℝ) :
    Dapp Y x φ = ∑' p, Dw Y x p * φ p := by
  refine (hasSum_sum_of_ne_finset_zero (s := Rg x) fun p hp => ?_).tsum_eq.symm
  by_contra h
  have h' := (Dw_supp hG (left_ne_zero_of_mul h)).2.2.2
  exact hp (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h')))

theorem Dw_row_zero (hG : Good Y CK) (x : ℝ) {p : ℕ} (hp : p ∉ Rg x) : Dw Y x p = 0 := by
  by_contra h
  exact hp (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (Dw_supp hG h).2.2.2)))

theorem Dseq_eq_tsum (hG : Good Y CK) (z : ℕ → ℝ) (p : ℕ) :
    Dseq Y z p = ∑' m, z m * Dw Y m p := by
  refine (hasSum_sum_of_ne_finset_zero (s := Finset.range p) fun m hm => ?_).tsum_eq.symm
  by_contra h
  have h' := (Dw_supp hG (right_ne_zero_of_mul h)).2.2.1
  exact hm (Finset.mem_range.2 (by exact_mod_cast h'))

theorem Dapp_of_lt {x : ℝ} (hx : x < Y) (φ : ℕ → ℝ) : Dapp Y x φ = 0 := by
  simp [Dapp, Dw_of_lt hx]

theorem Dsum_abs_le (hG : Good Y CK) {x : ℝ} (hx : 0 < x) {φ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p : ℕ, x < p → |φ p| ≤ M) :
    ∑ p ∈ Rg x, |Dw Y x p| * |φ p| ≤ 101 / 99 * M := by
  rcases lt_or_ge x Y with hxY | hYx
  · simp only [Dw_of_lt hxY, abs_zero, zero_mul, Finset.sum_const_zero]; positivity
  obtain ⟨-, -, -, -, -, -, hsum, -, -⟩ := hG.dw x hYx
  calc ∑ p ∈ Rg x, |Dw Y x p| * |φ p| ≤ ∑ p ∈ Rg x, |Dw Y x p| * M := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases h : Dw Y x p = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_left (hφ p (Dw_supp hG h).2.2.1) (abs_nonneg _)
    _ = (∑ p ∈ Rg x, |Dw Y x p|) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ 101 / 99 * M := mul_le_mul_of_nonneg_right hsum hM

theorem Dapp_abs_le (hG : Good Y CK) {x : ℝ} (hx : 0 < x) {φ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p : ℕ, x < p → |φ p| ≤ M) : |Dapp Y x φ| ≤ 101 / 99 * M := by
  refine le_trans ?_ (Dsum_abs_le hG hx hM hφ)
  unfold Dapp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun p _ => abs_mul _ _

theorem G_tail (hG : Good Y CK) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    ∀ p : ℕ, x < p → |Gt Y t p| ≤ Bt Y t * x ^ (-κ) := fun p hp => by
  rw [abs_of_pos (Gt_pos _ _ _)]
  exact (Gt_anti hG.Ypos ht.le hp.le).trans (Gt_bound hG.Ypos ht hx)

theorem GD_bound (hG : Good Y CK) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    |Dapp Y x (fun p => Gt Y t p)| ≤ 101 / 99 * (Bt Y t * x ^ (-κ)) :=
  Dapp_abs_le hG hx (mul_nonneg (Bt_pos Y t).le (rpow_nonneg hx.le _)) (G_tail hG ht hx)

/-! ### The Gaussian identity (5.3) -/

/-- (5.3), first line, from (2.7) by the substitution `y = B s`. -/
theorem gauss_scaled (hY : (0 : ℝ) < Y) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a) :
    IntegrableOn (fun y => Gt Y t y * Jb (2 * π * (a * y) ^ ((1 : ℝ) / 4) / Y)) (Set.Ioi 0) ∧
    (π ^ 2 / 2) / (Y : ℝ) ^ 2 *
        ∫ y in Set.Ioi (0 : ℝ), Gt Y t y * Jb (2 * π * (a * y) ^ ((1 : ℝ) / 4) / Y) =
      t ^ (-(2 : ℝ)) * Gt Y (1 / t) a := by
  have hb0 : (0 : ℝ) < (Y : ℝ) ^ 2 := by positivity
  obtain ⟨hI, hE⟩ := gauss_pair t (a / (Y : ℝ) ^ 2) ht (div_nonneg ha hb0.le)
  set g : ℝ → ℝ := fun y => Gt Y t y * Jb (2 * π * (a * y) ^ ((1 : ℝ) / 4) / Y) with hg
  have hsqY : Real.sqrt ((Y : ℝ) ^ 2) = Y := Real.sqrt_sq hY.le
  have key : ∀ s : ℝ, 0 ≤ s → g ((Y : ℝ) ^ 2 * s) =
      Real.exp (-π * t * Real.sqrt s) * Jb (2 * π * (a / (Y : ℝ) ^ 2 * s) ^ ((1 : ℝ) / 4)) := by
    intro s hs
    have e1 : -(π / Y) * t * Real.sqrt ((Y : ℝ) ^ 2 * s) = -π * t * Real.sqrt s := by
      rw [Real.sqrt_mul hb0.le, hsqY]; field_simp
    have e2 : 2 * π * (a * ((Y : ℝ) ^ 2 * s)) ^ ((1 : ℝ) / 4) / Y =
        2 * π * (a / (Y : ℝ) ^ 2 * s) ^ ((1 : ℝ) / 4) := by
      have e : a * ((Y : ℝ) ^ 2 * s) = (Y : ℝ) ^ 4 * (a / (Y : ℝ) ^ 2 * s) := by
        field_simp
      have h4 : ((Y : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = Y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le]; norm_num
      rw [e, mul_rpow (by positivity) (by positivity), h4]
      field_simp
    simp only [hg, Gt]
    rw [e1, e2]
  have hint : IntegrableOn (fun s => g ((Y : ℝ) ^ 2 * s)) (Set.Ioi 0) :=
    hI.congr_fun (fun s (hs : 0 < s) => (key s hs.le).symm) measurableSet_Ioi
  rw [integrableOn_Ioi_comp_mul_left_iff g 0 hb0, mul_zero] at hint
  refine ⟨hint, ?_⟩
  have h1 : ∫ y in Set.Ioi (0 : ℝ), g y = (Y : ℝ) ^ 2 * ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-π * t * Real.sqrt s) * Jb (2 * π * (a / (Y : ℝ) ^ 2 * s) ^ ((1 : ℝ) / 4)) := by
    have h := integral_comp_mul_left_Ioi' g 0 hb0
    rw [mul_zero, smul_eq_mul] at h
    rw [← h, setIntegral_congr_fun measurableSet_Ioi (fun s (hs : 0 < s) => key s hs.le)]
  change (π ^ 2 / 2) / (Y : ℝ) ^ 2 * ∫ y in Set.Ioi (0 : ℝ), g y = _
  rw [h1, show ∀ X : ℝ, π ^ 2 / 2 / (Y : ℝ) ^ 2 * ((Y : ℝ) ^ 2 * X) = π ^ 2 / 2 * X from
    fun X => by field_simp, hE]
  congr 1
  unfold Gt
  rw [Real.sqrt_div' a hb0.le, hsqY]
  congr 1
  field_simp

/-- (5.3), second line: `∫ G_t(y) L_x(y) dy = t^{-2} (G_{1/t}(x) - D_x G_{1/t})`. -/
theorem gauss_L (hG : Good Y CK) {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun y => Lx Y x y * Gt Y t y) (Set.Ioi 0) ∧
    ∫ y in Set.Ioi (0 : ℝ), Lx Y x y * Gt Y t y =
      t ^ (-(2 : ℝ)) * (Gt Y (1 / t) x - Dapp Y x (fun p => Gt Y (1 / t) p)) := by
  have hY := hG.Ypos
  set c : ℝ := (π ^ 2 / 2) / (Y : ℝ) ^ 2 with hc
  set J : ℝ → ℝ → ℝ := fun u y => Gt Y t y * Jb (2 * π * (u * y) ^ ((1 : ℝ) / 4) / Y) with hJdef
  have hJ : ∀ u : ℝ, 0 ≤ u → IntegrableOn (J u) (Set.Ioi 0) ∧
      c * ∫ y in Set.Ioi (0 : ℝ), J u y = t ^ (-(2 : ℝ)) * Gt Y (1 / t) u :=
    fun u hu => gauss_scaled hY ht hu
  have he : (fun y => Lx Y x y * Gt Y t y) =
      fun y => c * J x y - ∑ p ∈ Rg x, c * Dw Y x p * J p y := by
    funext y
    simp only [Lx, if_neg (not_le.mpr hx), Dapp, hJdef, hc, Rg]
    rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun p _ => by ring
  have I1 : IntegrableOn (fun y => c * J x y) (Set.Ioi 0) := (hJ x hx.le).1.const_mul c
  have I3 : ∀ p ∈ Rg x, IntegrableOn (fun y => c * Dw Y x p * J p y) (Set.Ioi 0) :=
    fun p _ => (hJ p (Nat.cast_nonneg p)).1.const_mul _
  have I2 : IntegrableOn (fun y => ∑ p ∈ Rg x, c * Dw Y x p * J p y) (Set.Ioi 0) :=
    integrable_finset_sum _ I3
  rw [he]
  refine ⟨I1.sub I2, ?_⟩
  rw [integral_sub I1 I2, integral_finset_sum _ I3, integral_const_mul, (hJ x hx.le).2]
  have h3 : ∀ p ∈ Rg x, ∫ y in Set.Ioi (0 : ℝ), c * Dw Y x p * J p y =
      Dw Y x p * (t ^ (-(2 : ℝ)) * Gt Y (1 / t) p) := fun p _ => by
    rw [integral_const_mul, ← (hJ p (Nat.cast_nonneg p)).2]; ring
  rw [Finset.sum_congr rfl h3, Dapp, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

/-! ### Lemma 6.1 -/

section theta
variable {z : ℕ → ℝ} {t : ℝ}

theorem dbd_G (hG : Good Y CK) (ht : 0 < t) {g : ℝ → ℝ} {A : ℝ} (h : Dbd g A) :
    IntegrableOn (fun y => g y * Gt Y t y) (Set.Ioi 0) := by
  refine (h.int.const_mul (Bt Y t)).mono' (h.meas.mul (Gt_meas Y t)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun y (hy : 0 < y) => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  calc |g y| * |Gt Y t y| ≤ |g y| * (Bt Y t * y ^ (-κ)) :=
        mul_le_mul_of_nonneg_left (Gt_abs_bound hG.Ypos ht hy) (abs_nonneg _)
    _ = Bt Y t * (y ^ (-κ) * |g y|) := by ring

theorem sum_zG (hG : Good Y CK) (hz : WSummable z) (hz0 : z 0 = 0) (ht : 0 < t) :
    Summable fun n : ℕ => z n * Gt Y t n := by
  refine Summable.of_norm_bounded (hz.mul_left (Bt Y t)) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hz0]
  · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc |z n| * |Gt Y t n| ≤ |z n| * (Bt Y t * (n : ℝ) ^ (-κ)) :=
          mul_le_mul_of_nonneg_left (Gt_abs_bound hG.Ypos ht hn') (abs_nonneg _)
      _ = Bt Y t * (|z n| * (n : ℝ) ^ (-κ)) := by ring

end theta

end SF.Lin
