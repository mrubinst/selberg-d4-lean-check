import SelbergFPRS.Exceptional.Tools

/-!
# Lemma 4.1: an exceptional point forces a large deviation on a unit interval

For `Z` large and `x ∈ [Z, 1.001 Z]` exceptional, with the proportion `ϖ = 0.997 Z^{θ₁} / Z`, every
`u' ∈ [u, u + 1]` (where `u = x` or `u = x + 100 h₁`, `h₁ = x^{θ₁}`, according to the window that
fails) satisfies `|ψ(u' + ϖu') - ψ(u') - ϖu'| ≥ 0.003 ϖ Z`, cf. (4.2)–(4.3) of the paper.
(The paper uses `[Z, 1.0005 Z]`, `ϖ = 0.999 Z^{θ₁-1}` and `0.008`; the constants here are cruder.)
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF.Exc

/-- The common proportion `ϖ = 0.997 Z^{θ₁} / Z` on `[Z, 1.001 Z]`. -/
def varpi (Z : ℝ) : ℝ := 997 / 1000 * Z ^ θ₁ / Z

/-- The deviation `ψ(u + ϖu) - ψ(u) - ϖu` of (2.2). -/
def Fdev (ϖ u : ℝ) : ℝ := psi (u + ϖ * u) - psi u - ϖ * u

/-- The conditions on `Z` used below; all hold for large `Z` (`good_eventually`). -/
structure Good (Z : ℝ) : Prop where
  two_le : 2 ≤ Z
  small : 200 * Z ^ θ₁ + 1 ≤ Z / 1000
  sq_le : (Z ^ θ₁) ^ 2 ≤ Z
  log_two : 1000 * Real.log 2 ≤ Real.log Z
  log_small : Real.log (3 * Z) * (1 + 2 * Real.log (3 * Z)) ≤ Z ^ θ₁ / 1000
  t_ge : 2 ≤ Z ^ θ₁
  log_sq : Real.log Z ^ 2 ≤ Z ^ (1 / 500 : ℝ)

lemma rpow_sq {Z : ℝ} (hZ : 0 ≤ Z) (r : ℝ) : (Z ^ r) ^ 2 = Z ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hZ]
  norm_num [mul_comm]

lemma good_eventually : ∀ᶠ Z : ℝ in atTop, Good Z := by
  have hpos : ∀ r : ℝ, 0 < r → ∀ C : ℝ, ∀ᶠ Z : ℝ in atTop, C ≤ Z ^ r :=
    fun r hr C => (tendsto_rpow_atTop hr).eventually_ge_atTop C
  have hlog : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ Z : ℝ in atTop, Real.log Z ≤ ε * Z ^ r := by
    intro r hr ε hε
    filter_upwards [(isLittleO_log_rpow_atTop hr).bound hε, eventually_ge_atTop 1] with Z hZ hZ1
    rwa [Real.norm_of_nonneg (Real.log_nonneg hZ1),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hZ
  filter_upwards [eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1000, hpos (17 / 25) (by norm_num) 201000,
    hpos (8 / 25) (by norm_num) 2, hlog (4 / 25) (by norm_num) (1 / 200) (by norm_num),
    hlog (1 / 1000) (by norm_num) 1 (by norm_num)] with Z hZ hL hw ht hl1 hl2
  have hθ : θ₁ = 8 / 25 := rfl
  have hZ2 : 2 ≤ Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  have hZtw : Z = Z ^ (8 / 25 : ℝ) * Z ^ (17 / 25 : ℝ) := by
    rw [← Real.rpow_add hZ0]; norm_num
  have hlog2 : 1000 * Real.log 2 ≤ Real.log Z := by linarith [Real.log_two_lt_d9]
  have hlogZ1 : 1 ≤ Real.log Z := by linarith [Real.log_two_gt_d9]
  refine ⟨hZ2, ?_, ?_, hlog2, ?_, by rw [hθ]; exact ht, ?_⟩
  · -- `200 t + 1 ≤ t w / 1000`
    rw [hθ]
    have h1 : Z ^ (8 / 25 : ℝ) * 201000 ≤ Z ^ (8 / 25 : ℝ) * Z ^ (17 / 25 : ℝ) :=
      mul_le_mul_of_nonneg_left hw (by linarith)
    linarith
  · rw [hθ, rpow_sq hZ0.le]
    calc Z ^ (2 * (8 / 25) : ℝ) ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
      _ = Z := Real.rpow_one Z
  · -- `log (3Z) (1 + 2 log (3Z)) ≤ 12 log² Z ≤ t / 1000`
    rw [hθ]
    have h3 : Real.log (3 * Z) ≤ 2 * Real.log Z := by
      rw [Real.log_mul (by norm_num) hZ0.ne']
      have : Real.log 3 ≤ Real.log Z := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h3' : 1 ≤ Real.log (3 * Z) := hlogZ1.trans (Real.log_le_log hZ0 (by linarith))
    have h4 : Real.log Z ^ 2 ≤ (1 / 200 * Z ^ (4 / 25 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hl1 2
    rw [mul_pow, rpow_sq hZ0.le] at h4
    have h5 : (2 * (4 / 25) : ℝ) = 8 / 25 := by norm_num
    rw [h5] at h4
    nlinarith
  · have h4 : Real.log Z ^ 2 ≤ (1 * Z ^ (1 / 1000 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hl2 2
    rw [one_mul, rpow_sq hZ0.le] at h4
    have h5 : (2 * (1 / 1000) : ℝ) = 1 / 500 := by norm_num
    rwa [h5] at h4

/-- The pointwise step of Lemma 4.1: (4.2) and (4.3). -/
lemma pointwise {Z x u u' : ℝ} (hG : Good Z) (hx1 : Z ≤ x) (hx2 : x ≤ 1001 / 1000 * Z)
    (hu : u = x ∨ u = x + 100 * x ^ θ₁)
    (hN : (primeCountIn u (x ^ θ₁) : ℝ) < 99 / 100 * x ^ θ₁ / Real.log x)
    (hu1 : u ≤ u') (hu2 : u' ≤ u + 1) :
    u' ∈ Set.Icc Z (2 * Z) ∧ (3 / 1000 * varpi Z * Z) ^ 2 ≤ Fdev (varpi Z) u' ^ 2 := by
  have hθ0 : (0 : ℝ) ≤ θ₁ := by norm_num [θ₁]
  have hθ1 : θ₁ ≤ 1 := by norm_num [θ₁]
  have hZ0 : 0 < Z := by linarith [hG.two_le]
  have hx0 : 0 < x := by linarith
  set t := Z ^ θ₁ with ht
  set h := x ^ θ₁ with hh
  have ht2 : 2 ≤ t := hG.t_ge
  have hsmall : 200 * t + 1 ≤ Z / 1000 := hG.small
  have hth : t ≤ h := Real.rpow_le_rpow hZ0.le hx1 hθ0
  have hht : h ≤ 1001 / 1000 * t := by
    calc h ≤ (1001 / 1000 * Z) ^ θ₁ := Real.rpow_le_rpow hx0.le hx2 hθ0
      _ = (1001 / 1000 : ℝ) ^ θ₁ * t := Real.mul_rpow (by norm_num) hZ0.le
      _ ≤ (1001 / 1000 : ℝ) ^ (1 : ℝ) * t :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1) (by linarith)
      _ = 1001 / 1000 * t := by rw [Real.rpow_one]
  -- position of `u'`
  have hu_lo : x ≤ u := by rcases hu with rfl | rfl <;> linarith
  have hu_hi : u ≤ x + 100 * h := by rcases hu with rfl | rfl <;> linarith
  have hu'1 : Z ≤ u' := by linarith
  have hu'2 : u' ≤ 1002 / 1000 * Z := by linarith
  -- the proportion: `0.997 t ≤ ϖu' ≤ t` (4.2)
  have hϖ : varpi Z = 997 / 1000 * t / Z := rfl
  have hϖZ : varpi Z * Z = 997 / 1000 * t := by rw [hϖ]; field_simp
  have hϖ0 : 0 ≤ varpi Z := by rw [hϖ]; positivity
  have hw_lo : 997 / 1000 * t ≤ varpi Z * u' := by
    rw [← hϖZ]; exact mul_le_mul_of_nonneg_left hu'1 hϖ0
  have hw_hi : varpi Z * u' ≤ t := by
    have h1 : varpi Z * u' ≤ varpi Z * (1002 / 1000 * Z) := mul_le_mul_of_nonneg_left hu'2 hϖ0
    have h2 : varpi Z * (1002 / 1000 * Z) = 1002 / 1000 * (997 / 1000 * t) := by
      rw [← hϖZ]; ring
    linarith
  set w := varpi Z * u' with hw
  set v := u' + w with hv
  -- ψ(v) - ψ(u') through primes and prime powers
  have hv1 : 1 ≤ v := by linarith
  have hgap : (v - u') ^ 2 ≤ u' := by
    have e : v - u' = w := by rw [hv]; ring
    rw [e]
    calc w ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) hw_hi 2
      _ ≤ Z := hG.sq_le
      _ ≤ u' := hu'1
  have hpsi := psi_sub_le u' v (by linarith) hgap hv1
  have hP := primes_card_le u h u' v (by linarith) (by linarith) hu1 (by linarith)
  set P : ℝ := (((Finset.Ioc ⌊u'⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) with hPdef
  set N : ℝ := (primeCountIn u h : ℝ) with hNdef
  have hP' : P ≤ N + 1 := by rw [hPdef, hNdef]; exact_mod_cast hP
  -- logarithms
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogZx : Real.log Z ≤ Real.log x := Real.log_le_log hZ0 hx1
  have hv2x : v ≤ 2 * x := by linarith
  have hlogv : Real.log v ≤ 1001 / 1000 * Real.log x := by
    have : Real.log v ≤ Real.log 2 + Real.log x := by
      rw [← Real.log_mul (by norm_num) hx0.ne']; exact Real.log_le_log (by linarith) hv2x
    linarith [hG.log_two]
  have hlogv0 : 0 ≤ Real.log v := Real.log_nonneg hv1
  have hlogv3 : Real.log v ≤ Real.log (3 * Z) := Real.log_le_log (by linarith) (by linarith)
  have hR : Real.log v * (1 + 2 * Real.log v) ≤ t / 1000 :=
    (mul_le_mul hlogv3 (by linarith) (by linarith) (by linarith)).trans hG.log_small
  -- the primes: `log v · N ≤ 1.001 · 0.99 h`
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hNlog : N * Real.log x ≤ 99 / 100 * h := ((lt_div_iff₀ hlogx).mp hN).le
  have hmain : Real.log v * N ≤ 1001 / 1000 * (99 / 100 * h) := by
    calc Real.log v * N ≤ 1001 / 1000 * Real.log x * N := mul_le_mul_of_nonneg_right hlogv hN0
      _ = 1001 / 1000 * (N * Real.log x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNlog (by norm_num)
  -- (4.3): the deviation is at most `-0.003 ϖ Z`
  have hc : 3 / 1000 * varpi Z * Z = 3 / 1000 * (997 / 1000 * t) := by rw [mul_assoc, hϖZ]
  have hF : Fdev (varpi Z) u' ≤ -(3 / 1000 * varpi Z * Z) := by
    have e : Fdev (varpi Z) u' = psi v - psi u' - w := rfl
    rw [e, hc]
    have e1 : Real.log v * (P + 2 * Real.log v) = Real.log v * P + 2 * (Real.log v * Real.log v) := by
      ring
    have e2 : Real.log v * (1 + 2 * Real.log v) = Real.log v + 2 * (Real.log v * Real.log v) := by
      ring
    have e3 : Real.log v * P ≤ Real.log v * N + Real.log v := by
      have := mul_le_mul_of_nonneg_left hP' hlogv0
      linarith [show Real.log v * (N + 1) = Real.log v * N + Real.log v by ring]
    linarith
  have hA : 0 ≤ 3 / 1000 * varpi Z * Z := by rw [hc]; positivity
  refine ⟨⟨hu'1, by linarith⟩, ?_⟩
  nlinarith [mul_nonneg (by linarith : 0 ≤ -Fdev (varpi Z) u' - 3 / 1000 * varpi Z * Z)
    (by linarith : 0 ≤ 3 / 1000 * varpi Z * Z - Fdev (varpi Z) u')]

end SF.Exc
