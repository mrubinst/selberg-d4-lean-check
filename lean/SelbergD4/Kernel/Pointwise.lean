import SelbergD4.Kernel.Regularity

/-!
# The pointwise bound (5.7) for `L_x(y)`

With `v = ψ(x) = 2π (x y)^{1/4} / Y` and `η = h/x` (`η = 1` for `x < Y`):
* (Taylor, (5.6) + (4.8)) if `v ≤ 1/η` then `B |L_x(y)| ≤ K₁ η^{3/2}`;
* (decay, Lemma 2.1 + (4.5)) always `B |L_x(y)| ≤ K₂ v^{-3/2}`.
Together these give (5.7) in the form `B |L_x(y)| ≤ C min(η^{3/2}, v^{-3/2})`
(for `v ≤ 1/η` we have `η²(1+v)^{1/2} ≪ η^{3/2}`).
-/

noncomputable section
open Real Filter MeasureTheory

namespace SD4
namespace KernelAux

theorem Jb_differentiable : Differentiable ℝ Jb :=
  Jb_contDiff.differentiable (by norm_num)

theorem Jb_deriv_differentiable : Differentiable ℝ (deriv Jb) := by
  have h := Jb_contDiff.differentiable_iteratedDeriv 1 (by norm_num)
  rwa [iteratedDeriv_one] at h

/-- `ψ(u) = 2π (u y)^{1/4} / Y`, so that `J_y(u) = J(ψ(u))` (5.1). -/
def psiY (Y : ℕ) (y u : ℝ) : ℝ := 2 * π * (u * y) ^ ((1 : ℝ) / 4) / Y

/-- `η(x) = h/x` for `x ≥ Y`, `η(x) = 1` for `x < Y` (Lemma 5.1). -/
def etaK (Y : ℕ) (x : ℝ) : ℝ := if x < Y then 1 else hl x / x

lemma psiY_nonneg (Y : ℕ) {y u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) : 0 ≤ psiY Y y u := by
  unfold psiY; positivity

lemma psiY_pos {Y : ℕ} (hY : (0 : ℝ) < Y) {y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    0 < psiY Y y u := by
  unfold psiY; have := mul_pos hu hy; positivity

lemma psiY_mono (Y : ℕ) {y u u' : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (huu : u ≤ u') :
    psiY Y y u ≤ psiY Y y u' := by
  unfold psiY
  have h1 : (u * y) ^ ((1 : ℝ) / 4) ≤ (u' * y) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (mul_nonneg hu hy) (mul_le_mul_of_nonneg_right huu hy) (by norm_num)
  have : 0 ≤ 2 * π := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 this
  exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg Y)

/-- `ψ(u) ≤ 2 ψ(x)` for `u ≤ 2x`. -/
lemma psiY_le_two (Y : ℕ) {y x u : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x) (hu : 0 ≤ u) (hux : u ≤ 2 * x) :
    psiY Y y u ≤ 2 * psiY Y y x := by
  have h1 := psiY_mono Y hy hu hux
  have h2 : psiY Y y (2 * x) = 2 ^ ((1 : ℝ) / 4) * psiY Y y x := by
    unfold psiY
    rw [show 2 * x * y = 2 * (x * y) by ring, Real.mul_rpow (by norm_num) (mul_nonneg hx hy)]
    ring
  have h3 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have h4 := psiY_nonneg Y hy hx
  rw [h2] at h1
  nlinarith

lemma hasDerivAt_psiY (Y : ℕ) {y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    HasDerivAt (psiY Y y) (psiY Y y u / (4 * u)) u := by
  have huy : 0 < u * y := mul_pos hu hy
  have h1 : HasDerivAt (fun u : ℝ => u * y) y u := by
    simpa using (hasDerivAt_id u).mul_const y
  have h2 := (((Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 4) (Or.inl huy.ne')).comp u h1).const_mul
    (2 * π)).div_const (Y : ℝ)
  convert h2 using 1
  · rfl
  rw [Real.rpow_sub_one huy.ne']
  unfold psiY
  have hu' := hu.ne'
  have hy' := hy.ne'
  field_simp

/-- `φ'(u)` for `φ(u) = J(ψ(u))`. -/
def phi1 (Y : ℕ) (y u : ℝ) : ℝ := deriv Jb (psiY Y y u) * (psiY Y y u / (4 * u))

/-- `φ''(u) = (J''(ψ) ψ² - 3 J'(ψ) ψ) / (16 u²)` (5.6). -/
def phi2 (Y : ℕ) (y u : ℝ) : ℝ :=
  (deriv (deriv Jb) (psiY Y y u) * psiY Y y u ^ 2 - 3 * deriv Jb (psiY Y y u) * psiY Y y u) /
    (16 * u ^ 2)

lemma hasDerivAt_phi (Y : ℕ) {y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    HasDerivAt (fun u => Jb (psiY Y y u)) (phi1 Y y u) u :=
  (Jb_differentiable _).hasDerivAt.comp u (hasDerivAt_psiY Y hy hu)

lemma hasDerivAt_phi1 (Y : ℕ) {y u : ℝ} (hy : 0 < y) (hu : 0 < u) :
    HasDerivAt (phi1 Y y) (phi2 Y y u) u := by
  have hA := (Jb_deriv_differentiable _).hasDerivAt.comp u (hasDerivAt_psiY Y hy hu)
  have hB := (hasDerivAt_psiY Y hy hu).div ((hasDerivAt_id' u).const_mul 4)
    (by positivity : (4 : ℝ) * u ≠ 0)
  have h := hA.mul hB
  convert h using 1
  · rfl
  simp only [Pi.div_apply, Function.comp]
  unfold phi2
  have hu' := hu.ne'
  field_simp
  ring

lemma J12_bound {CJ : ℝ}
    (hJ : ∀ v : ℝ, 0 ≤ v →
      |Jb v| + |deriv Jb v| + |deriv (deriv Jb) v| ≤ CJ * (1 + v) ^ (-(3 / 2 : ℝ)))
    {w : ℝ} (hw : 0 ≤ w) :
    |deriv (deriv Jb) w * w ^ 2 - 3 * deriv Jb w * w| ≤ 3 * CJ * (1 + w) ^ ((1 : ℝ) / 2) := by
  have h := hJ w hw
  have h1 : |deriv Jb w| + |deriv (deriv Jb) w| ≤ CJ * (1 + w) ^ (-(3 / 2 : ℝ)) := by
    linarith [abs_nonneg (Jb w)]
  have hpow : (1 + w) ^ (-(3 / 2 : ℝ)) * (1 + w) ^ 2 = (1 + w) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
    norm_num
  have a1 : w ^ 2 ≤ (1 + w) ^ 2 := by nlinarith
  have a2 : w ≤ (1 + w) ^ 2 := by nlinarith
  have b1 := abs_nonneg (deriv Jb w)
  have b2 := abs_nonneg (deriv (deriv Jb) w)
  calc |deriv (deriv Jb) w * w ^ 2 - 3 * deriv Jb w * w|
      ≤ |deriv (deriv Jb) w * w ^ 2| + |3 * deriv Jb w * w| := abs_sub _ _
    _ = |deriv (deriv Jb) w| * w ^ 2 + 3 * |deriv Jb w| * w := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), abs_of_nonneg hw]
        norm_num
    _ ≤ 3 * (|deriv Jb w| + |deriv (deriv Jb) w|) * (1 + w) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left a1 b2, mul_le_mul_of_nonneg_left a2 b1,
          mul_nonneg b2 (sq_nonneg (1 + w))]
    _ ≤ 3 * (CJ * (1 + w) ^ (-(3 / 2 : ℝ))) * (1 + w) ^ 2 := by gcongr
    _ = 3 * CJ * (1 + w) ^ ((1 : ℝ) / 2) := by rw [← hpow]; ring

lemma eta_pow {η : ℝ} (hη : 0 < η) :
    η ^ 2 * (3 / η) ^ ((1 : ℝ) / 2) = 3 ^ ((1 : ℝ) / 2) * η ^ ((3 : ℝ) / 2) := by
  have h1 : η ^ ((3 : ℝ) / 2) * η ^ ((1 : ℝ) / 2) = η ^ 2 := by
    rw [← Real.rpow_add hη, show (3 : ℝ) / 2 + 1 / 2 = 2 by norm_num, Real.rpow_two]
  have h2 : 0 < η ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hη _
  rw [Real.div_rpow (by norm_num) hη.le, ← h1]
  field_simp

lemma Lx_eq (Y : ℕ) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Lx Y x y = (π ^ 2 / 2) / (Y : ℝ) ^ 2 *
      (Jb (psiY Y y x) - Dapp Y x (fun p => Jb (psiY Y y p))) := by
  unfold Lx
  split_ifs with h
  · exact absurd h (not_le.mpr hx)
  · rfl

lemma Dapp_eq_zero {Y : ℕ} {x : ℝ} (hx : x < Y) (φ : ℕ → ℝ) : Dapp Y x φ = 0 := by
  simp [Dapp, Dw, hx]

/-- (4.5): `|D_x φ| ≤ (101/99) sup_{p > x} |φ(p)|`. -/
lemma Dapp_abs_le {Y : ℕ} {x : ℝ}
    (hsupp : ∀ p : ℕ, Dw Y x p ≠ 0 → p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 101 * hl x)
    (hsum : ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p| ≤ 101 / 99)
    (φ : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ p : ℕ, x < p → |φ p| ≤ M) :
    |Dapp Y x φ| ≤ 101 / 99 * M := by
  unfold Dapp
  calc |∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), Dw Y x p * φ p|
      ≤ ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p * φ p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p| * M := by
        apply Finset.sum_le_sum
        intro p _
        rw [abs_mul]
        by_cases h0 : Dw Y x p = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hφ p (hsupp p h0).2.1) (abs_nonneg _)
    _ = (∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p|) * M := by
        rw [Finset.sum_mul]
    _ ≤ 101 / 99 * M := mul_le_mul_of_nonneg_right hsum hM

/-- (5.7), in the two halves used below. -/
theorem pointwise_bound : ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ᶠ Y : ℕ in atTop, ∀ x : ℝ, 0 < x →
    0 < etaK Y x ∧ etaK Y x ≤ 1 ∧ ∀ y : ℝ, 0 < y →
      (psiY Y y x ≤ 1 / etaK Y x → |Lx Y x y| ≤ K₁ / (Y : ℝ) ^ 2 * etaK Y x ^ ((3 : ℝ) / 2)) ∧
      |Lx Y x y| ≤ K₂ / (Y : ℝ) ^ 2 * psiY Y y x ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨CJ, hCJ, hJ⟩ := Jb_decay
  set K₀ : ℝ := 1 / 2 * 101 ^ 2 * (101 / 99) * (3 / 16) * CJ * 3 ^ ((1 : ℝ) / 2) with hK₀
  have hK₀pos : 0 < K₀ := by positivity
  refine ⟨π ^ 2 / 2 * (1 + K₀), π ^ 2 / 2 * (200 / 99 * CJ), by positivity, by positivity, ?_⟩
  filter_upwards [Dw_props, taylor_D, eventually_ge_atTop 1] with Y hD hT hY1
  intro x hx
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hY2 : (0 : ℝ) < (Y : ℝ) ^ 2 := by positivity
  have hc : (0 : ℝ) < π ^ 2 / 2 / (Y : ℝ) ^ 2 := by positivity
  have hJabs : ∀ w : ℝ, 0 ≤ w → |Jb w| ≤ CJ * (1 + w) ^ (-(3 / 2 : ℝ)) := fun w hw => by
    have := hJ w hw
    linarith [abs_nonneg (deriv Jb w), abs_nonneg (deriv (deriv Jb) w)]
  have hdec : ∀ w : ℝ, 0 < w → |Jb w| ≤ CJ * w ^ (-(3 / 2 : ℝ)) := fun w hw =>
    (hJabs w hw.le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hw (by linarith) (by norm_num)) hCJ.le)
  by_cases hxY : x < Y
  · have heta : etaK Y x = 1 := by simp [etaK, hxY]
    refine ⟨by rw [heta]; norm_num, by rw [heta], fun y hy => ⟨fun _ => ?_, ?_⟩⟩
    · rw [Lx_eq Y hx, Dapp_eq_zero hxY, sub_zero, abs_mul, abs_of_pos hc, heta, Real.one_rpow,
        mul_one]
      calc π ^ 2 / 2 / (Y : ℝ) ^ 2 * |Jb (psiY Y y x)| ≤ π ^ 2 / 2 / (Y : ℝ) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left (Jb_abs_le_one _) hc.le
        _ ≤ π ^ 2 / 2 * (1 + K₀) / (Y : ℝ) ^ 2 := by
            rw [mul_one, div_le_div_iff_of_pos_right hY2]
            exact le_mul_of_one_le_right (by positivity) (by linarith)
    · have hv := psiY_pos hYpos hy hx
      have ht : 0 ≤ psiY Y y x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
      rw [Lx_eq Y hx, Dapp_eq_zero hxY, sub_zero, abs_mul, abs_of_pos hc]
      calc π ^ 2 / 2 / (Y : ℝ) ^ 2 * |Jb (psiY Y y x)|
          ≤ π ^ 2 / 2 / (Y : ℝ) ^ 2 * (CJ * psiY Y y x ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdec _ hv) hc.le
        _ ≤ π ^ 2 / 2 / (Y : ℝ) ^ 2 * (CJ * psiY Y y x ^ (-(3 / 2 : ℝ))) * (200 / 99) :=
            le_mul_of_one_le_right (by positivity) (by norm_num)
        _ = π ^ 2 / 2 * (200 / 99 * CJ) / (Y : ℝ) ^ 2 * psiY Y y x ^ (-(3 / 2 : ℝ)) := by ring
  · have hxY' : (Y : ℝ) ≤ x := not_lt.mp hxY
    obtain ⟨hθ1, -, h101, hsupp, -, -, hsum, -, -⟩ := hD x hxY'
    have heta : etaK Y x = hl x / x := by simp [etaK, hxY]
    have hh : 0 < hl x := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) hθ1
    set η := hl x / x with hηdef
    have hη : 0 < η := div_pos hh hx
    have hη1 : η ≤ 1 := (div_le_one hx).mpr (by linarith)
    have hhx : hl x = η * x := by rw [hηdef]; field_simp
    refine ⟨by rw [heta]; exact hη, by rw [heta]; exact hη1, fun y hy => ⟨fun hv1 => ?_, ?_⟩⟩
    · -- Taylor: (5.6) and (4.8)
      rw [heta] at hv1 ⊢
      have hv := psiY_pos hYpos hy hx
      set M : ℝ := 3 * CJ * (3 / η) ^ ((1 : ℝ) / 2) / (16 * x ^ 2) with hM
      have key := hT x hxY' (fun u => Jb (psiY Y y u)) (phi1 Y y) (phi2 Y y) M (by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
        refine ⟨hasDerivAt_phi Y hy hu0, hasDerivAt_phi1 Y hy hu0, ?_⟩
        have hw := psiY_nonneg Y hy.le hu0.le
        have hw2 : psiY Y y u ≤ 2 * psiY Y y x :=
          psiY_le_two Y hy.le hx.le hu0.le (by linarith [hu.2])
        have hw3 : 1 + psiY Y y u ≤ 3 / η := by
          have h1 : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
          have h2 : 3 / η = 1 / η + 2 * (1 / η) := by ring
          linarith
        unfold phi2
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 16 * u ^ 2)]
        calc |deriv (deriv Jb) (psiY Y y u) * psiY Y y u ^ 2 -
                3 * deriv Jb (psiY Y y u) * psiY Y y u| / (16 * u ^ 2)
            ≤ 3 * CJ * (1 + psiY Y y u) ^ ((1 : ℝ) / 2) / (16 * u ^ 2) :=
              div_le_div_of_nonneg_right (J12_bound hJ hw) (by positivity)
          _ ≤ 3 * CJ * (3 / η) ^ ((1 : ℝ) / 2) / (16 * u ^ 2) := by
              gcongr
          _ ≤ M := by
              rw [hM]
              gcongr
              all_goals exact hu.1)
      have hval : 1 / 2 * (101 * hl x) ^ 2 * (101 / 99) * M = K₀ * η ^ ((3 : ℝ) / 2) := by
        rw [hhx, hM]
        have hx' := hx.ne'
        calc 1 / 2 * (101 * (η * x)) ^ 2 * (101 / 99) *
              (3 * CJ * (3 / η) ^ ((1 : ℝ) / 2) / (16 * x ^ 2))
            = 1 / 2 * 101 ^ 2 * (101 / 99) * (3 / 16) * CJ *
                (η ^ 2 * (3 / η) ^ ((1 : ℝ) / 2)) := by
              field_simp
          _ = K₀ * η ^ ((3 : ℝ) / 2) := by rw [eta_pow hη, hK₀]; ring
      rw [hval] at key
      rw [Lx_eq Y hx, abs_mul, abs_of_pos hc]
      have hη32 : 0 ≤ η ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hη.le _
      calc π ^ 2 / 2 / (Y : ℝ) ^ 2 * |Jb (psiY Y y x) - Dapp Y x (fun p => Jb (psiY Y y p))|
          ≤ π ^ 2 / 2 / (Y : ℝ) ^ 2 * (K₀ * η ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left key hc.le
        _ ≤ π ^ 2 / 2 / (Y : ℝ) ^ 2 * ((1 + K₀) * η ^ ((3 : ℝ) / 2)) := by
            gcongr; linarith
        _ = π ^ 2 / 2 * (1 + K₀) / (Y : ℝ) ^ 2 * η ^ ((3 : ℝ) / 2) := by ring
    · -- decay: Lemma 2.1 and (4.5)
      have hv := psiY_pos hYpos hy hx
      have ht : 0 ≤ psiY Y y x ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
      have hDb : |Dapp Y x (fun p => Jb (psiY Y y p))| ≤
          101 / 99 * (CJ * psiY Y y x ^ (-(3 / 2 : ℝ))) :=
        Dapp_abs_le hsupp hsum _ _ (by positivity) (fun p hp => by
          have hmono : psiY Y y x ≤ psiY Y y p := psiY_mono Y hy.le hx.le hp.le
          calc |Jb (psiY Y y p)| ≤ CJ * (1 + psiY Y y p) ^ (-(3 / 2 : ℝ)) :=
                hJabs _ (le_trans hv.le hmono)
            _ ≤ CJ * (1 + psiY Y y x) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)) hCJ.le
            _ ≤ CJ * psiY Y y x ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_nonpos hv (by linarith) (by norm_num)) hCJ.le)
      have hJx := hdec _ hv
      rw [Lx_eq Y hx, abs_mul, abs_of_pos hc]
      calc π ^ 2 / 2 / (Y : ℝ) ^ 2 * |Jb (psiY Y y x) - Dapp Y x (fun p => Jb (psiY Y y p))|
          ≤ π ^ 2 / 2 / (Y : ℝ) ^ 2 *
              (|Jb (psiY Y y x)| + |Dapp Y x (fun p => Jb (psiY Y y p))|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) hc.le
        _ ≤ π ^ 2 / 2 / (Y : ℝ) ^ 2 * (CJ * psiY Y y x ^ (-(3 / 2 : ℝ)) +
              101 / 99 * (CJ * psiY Y y x ^ (-(3 / 2 : ℝ)))) := by gcongr
        _ = π ^ 2 / 2 * (200 / 99 * CJ) / (Y : ℝ) ^ 2 * psiY Y y x ^ (-(3 / 2 : ℝ)) := by ring

end KernelAux
end SD4
