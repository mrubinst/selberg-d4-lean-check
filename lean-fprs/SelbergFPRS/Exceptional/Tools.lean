import SelbergFPRS.Params
import SelbergFPRS.Inputs

/-!
# Auxiliary lemmas for Lemma 4.1 (module Exceptional)

* `psi` is monotone, nonnegative, and `ψ(b) - ψ(a)` is a sum over `(a, b]`;
* `psi_sub_le`: in a short interval `(a, b]` with `(b-a)² ≤ a`, `ψ(b) - ψ(a)` is at most
  `log b · (#primes + 2 log b)`: each exponent `j ≥ 2` gives at most one prime power `p^j`;
* `volume_le_image`: an expanding map does not decrease outer measure;
* `card_le_volume`: disjoint unit intervals in a set `B` bound their number by `|B|`.
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF.Exc

open ArithmeticFunction

/-! ## Chebyshev's function -/

lemma psi_eq_sum (x : ℝ) : psi x = ∑ n ∈ Finset.Iic ⌊x⌋₊, Λ n := rfl

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x :=
  Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

lemma psi_mono : Monotone psi := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Iic_subset_Iic.mpr (Nat.floor_le_floor hxy)) (fun _ _ _ => vonMangoldt_nonneg)

lemma psi_sub (x y : ℝ) (hxy : x ≤ y) :
    psi y - psi x = ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, Λ n := by
  have h := Nat.floor_le_floor (R := ℝ) hxy
  rw [psi_eq_sum, psi_eq_sum, ← Finset.Iic_union_Ioc_eq_Iic h,
    Finset.sum_union (Finset.Iic_disjoint_Ioc le_rfl)]
  ring

/-! ## Prime powers in a short interval -/

/-- Two prime powers `p^j < q^j` with `p < q`, `j ≥ 2`, are separated by at least `p^{j-1}`, whose
square is at least `p^j`. -/
lemma pow_gap {p q j : ℕ} (hpq : p < q) (hj : 2 ≤ j) :
    p ^ j + p ^ (j - 1) ≤ q ^ j ∧ p ^ j ≤ (p ^ (j - 1)) ^ 2 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · calc p ^ (i + 1) + p ^ i = (p + 1) * p ^ i := by ring
      _ ≤ (p + 1) * (p + 1) ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (p + 1) ^ (i + 1) := by ring
      _ ≤ q ^ (i + 1) := Nat.pow_le_pow_left hpq _
  · rw [← pow_mul]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [zero_pow (show i + 1 ≠ 0 by omega)]
    · exact Nat.pow_le_pow_right hp (by omega)

/-- The proper prime powers in `(a, b]`, when `(b - a)² ≤ a`, number at most `log₂ ⌊b⌋`. -/
lemma card_proper_prime_pow_le (a b : ℝ) (hgap : (b - a) ^ 2 ≤ a) :
    ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun n => IsPrimePow n ∧ ¬ n.Prime).card ≤
      Nat.log 2 ⌊b⌋₊ := by
  set S := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter fun n => IsPrimePow n ∧ ¬ n.Prime
  -- the exponent `j` with `n = (minFac n)^j`
  let f : ℕ → ℕ := fun n => n.factorization n.minFac
  have key : ∀ n ∈ S, n.minFac.Prime ∧ n.minFac ^ f n = n ∧ 2 ≤ f n ∧ a < n ∧ (n : ℝ) ≤ b ∧
      n ≤ ⌊b⌋₊ := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨h1, h2⟩, hpp, hnp⟩ := hn
    have hn1 : n ≠ 1 := hpp.ne_one
    have hmin := hpp.minFac_pow_factorization_eq
    have hprime : n.minFac.Prime := Nat.minFac_prime hn1
    refine ⟨hprime, hmin, ?_, ?_, ?_, h2⟩
    · by_contra hlt
      interval_cases h : f n
      · simp only [f] at h; rw [h, pow_zero] at hmin; exact hn1 hmin.symm
      · simp only [f] at h; rw [h, pow_one] at hmin; exact hnp (hmin ▸ hprime)
    · exact Nat.lt_of_floor_lt h1
    · exact (Nat.le_floor_iff' (by omega)).mp h2
  -- distinct elements of `S` have distinct exponents
  have sep : ∀ n ∈ S, ∀ m ∈ S, f n = f m → n.minFac < m.minFac → False := by
    intro n hn m hm hf hlt
    obtain ⟨-, hn1, hj, hn2, -, -⟩ := key n hn
    obtain ⟨-, hm1, -, -, hm3, -⟩ := key m hm
    obtain ⟨g1, g2⟩ := pow_gap hlt hj
    set d := n.minFac ^ (f n - 1)
    have g1' : n + d ≤ m := by
      calc n + d = n.minFac ^ f n + d := by rw [hn1]
        _ ≤ m.minFac ^ f n := g1
        _ = m := by rw [hf, hm1]
    have g2' : n ≤ d ^ 2 := by
      calc n = n.minFac ^ f n := hn1.symm
        _ ≤ d ^ 2 := g2
    have e1 : (n : ℝ) + d ≤ m := by exact_mod_cast g1'
    have e2 : (n : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast g2'
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have h3 : (d : ℝ) < b - a := by linarith
    have h4 : (d : ℝ) ^ 2 < (b - a) ^ 2 := by nlinarith
    linarith
  have hmaps : Set.MapsTo f S (Finset.Icc 2 (Nat.log 2 ⌊b⌋₊)) := by
    intro n hn
    obtain ⟨hp, hn1, hj, -, -, hb⟩ := key n hn
    simp only [Finset.coe_Icc, Set.mem_Icc]
    refine ⟨hj, Nat.le_log_of_pow_le (by norm_num) ?_⟩
    calc 2 ^ f n ≤ n.minFac ^ f n := Nat.pow_le_pow_left hp.two_le _
      _ = n := hn1
      _ ≤ ⌊b⌋₊ := hb
  have hinj : Set.InjOn f S := by
    intro n hn m hm hf
    have hpq : n.minFac = m.minFac := by
      rcases lt_trichotomy n.minFac m.minFac with h | h | h
      · exact (sep n hn m hm hf h).elim
      · exact h
      · exact (sep m hm n hn hf.symm h).elim
    rw [← (key n hn).2.1, ← (key m hm).2.1, hpq]
    exact congrArg _ hf
  calc S.card ≤ (Finset.Icc 2 (Nat.log 2 ⌊b⌋₊)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ Nat.log 2 ⌊b⌋₊ := by simp

/-- `log₂ ⌊b⌋ ≤ 2 log b`. -/
lemma natLog_le (b : ℝ) (hb : 1 ≤ b) : (Nat.log 2 ⌊b⌋₊ : ℝ) ≤ 2 * Real.log b := by
  have hf : ⌊b⌋₊ ≠ 0 := (Nat.floor_pos.mpr hb).ne'
  have h1 : 2 ^ Nat.log 2 ⌊b⌋₊ ≤ ⌊b⌋₊ := Nat.pow_log_le_self 2 hf
  have h2 : (2 : ℝ) ^ Nat.log 2 ⌊b⌋₊ ≤ b :=
    (by exact_mod_cast h1 : ((2 ^ Nat.log 2 ⌊b⌋₊ : ℕ) : ℝ) ≤ ⌊b⌋₊).trans' (by simp) |>.trans
      (Nat.floor_le (by linarith))
  have h3 : (Nat.log 2 ⌊b⌋₊ : ℝ) * Real.log 2 ≤ Real.log b := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) h2
  have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h5 : (0 : ℝ) ≤ Nat.log 2 ⌊b⌋₊ := Nat.cast_nonneg _
  nlinarith

/-- `ψ(b) - ψ(a) ≤ log b · (#{p ∈ (a, b]} + 2 log b)` when `(b - a)² ≤ a`. -/
lemma psi_sub_le (a b : ℝ) (hab : a ≤ b) (hgap : (b - a) ^ 2 ≤ a) (hb : 1 ≤ b) :
    psi b - psi a ≤
      Real.log b * ((((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) + 2 * Real.log b) := by
  rw [psi_sub a b hab]
  set I := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb
  have e1 : ∑ n ∈ I, Λ n = ∑ n ∈ I.filter IsPrimePow, Λ n :=
    (Finset.sum_filter_of_ne fun n _ hn => vonMangoldt_ne_zero_iff.mp hn).symm
  have e2 : ∑ n ∈ I.filter IsPrimePow, Λ n ≤ ∑ n ∈ I.filter IsPrimePow, Real.log b := by
    apply Finset.sum_le_sum
    intro n hn
    simp only [I, Finset.mem_filter, Finset.mem_Ioc] at hn
    have hn0 : n ≠ 0 := by omega
    have hnb : (n : ℝ) ≤ b := (Nat.le_floor_iff' hn0).mp hn.1.2
    exact vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hnb)
  have e3 : (I.filter IsPrimePow).card ≤
      (I.filter Nat.Prime).card + (I.filter fun n => IsPrimePow n ∧ ¬ n.Prime).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases hp : n.Prime
    · exact Or.inl ⟨hn.1, hp⟩
    · exact Or.inr ⟨hn.1, hn.2, hp⟩
  have e4 := card_proper_prime_pow_le a b hgap
  have e5 := natLog_le b hb
  rw [e1]
  refine e2.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have e3' : ((I.filter IsPrimePow).card : ℝ) ≤ ((I.filter Nat.Prime).card : ℝ) + 2 * Real.log b := by
    have : ((I.filter IsPrimePow).card : ℝ) ≤
        ((I.filter Nat.Prime).card : ℝ) + ((I.filter fun n => IsPrimePow n ∧ ¬ n.Prime).card : ℝ) := by
      exact_mod_cast e3
    have : ((I.filter fun n => IsPrimePow n ∧ ¬ n.Prime).card : ℝ) ≤ Nat.log 2 ⌊b⌋₊ := by
      exact_mod_cast e4
    linarith
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left e3' hlogb

/-- A window `(u', v]` inside `(u, u + h + 1]` has at most one more prime than `(u, u + h]`. -/
lemma primes_card_le (u h u' v : ℝ) (hu : 0 ≤ u) (hh : 0 ≤ h) (h1 : u ≤ u') (h2 : v ≤ u + h + 1) :
    ((Finset.Ioc ⌊u'⌋₊ ⌊v⌋₊).filter Nat.Prime).card ≤ primeCountIn u h + 1 := by
  have hf1 : ⌊u⌋₊ ≤ ⌊u'⌋₊ := Nat.floor_le_floor h1
  have hf2 : ⌊v⌋₊ ≤ ⌊u + h⌋₊ + 1 := by
    rw [← Nat.floor_add_one (by linarith)]
    exact Nat.floor_le_floor h2
  unfold primeCountIn primesIn
  refine (Finset.card_le_card ?_).trans (Finset.card_insert_le (⌊u + h⌋₊ + 1) _)
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert] at hn ⊢
  by_cases hn' : n = ⌊u + h⌋₊ + 1
  · exact Or.inl hn'
  · right
    exact ⟨⟨by omega, by omega⟩, hn.2⟩

/-! ## Measure lemmas -/

/-- An expanding map does not decrease (outer) Lebesgue measure. -/
lemma volume_le_image (s : Set ℝ) (g : ℝ → ℝ)
    (hg : ∀ x ∈ s, ∀ y ∈ s, |x - y| ≤ |g x - g y|) : volume s ≤ volume (g '' s) := by
  set ginv := Function.invFunOn g s
  have hmem : ∀ y ∈ g '' s, ginv y ∈ s ∧ g (ginv y) = y :=
    fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have hlip : LipschitzOnWith 1 ginv (g '' s) := LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
    obtain ⟨h1, h2⟩ := hmem y hy
    obtain ⟨h3, h4⟩ := hmem z hz
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    calc |ginv y - ginv z| ≤ |g (ginv y) - g (ginv z)| := hg _ h1 _ h3
      _ = |y - z| := by rw [h2, h4]
  have hsub : s ⊆ ginv '' (g '' s) := by
    intro x hx
    refine ⟨g x, ⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨h1, h2⟩ := hmem (g x) ⟨x, hx, rfl⟩
    have := hg _ h1 _ hx
    rw [h2, sub_self, abs_zero] at this
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  calc volume s ≤ volume (ginv '' (g '' s)) := measure_mono hsub
    _ ≤ volume (g '' s) := by
      have := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
      simpa [MeasureTheory.hausdorffMeasure_real] using this

/-- Disjoint unit intervals `[φ n, φ n + 1)` inside `B`: their number is at most `|B|`. -/
lemma card_le_volume (N : Finset ℕ) (φ : ℕ → ℝ) (hφ : ∀ m n, m < n → φ m + 1 ≤ φ n)
    (B : Set ℝ) (hB : ∀ n ∈ N, Set.Ico (φ n) (φ n + 1) ⊆ B) :
    (N.card : ENNReal) ≤ volume B := by
  have hdisj : (N : Set ℕ).PairwiseDisjoint (fun n => Set.Ico (φ n) (φ n + 1)) := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Ico] at hx hx'
    rcases lt_or_gt_of_ne hmn with h | h
    · linarith [hφ m n h]
    · linarith [hφ n m h]
  calc (N.card : ENNReal) = ∑ n ∈ N, volume (Set.Ico (φ n) (φ n + 1)) := by
        simp [Real.volume_Ico]
    _ = volume (⋃ n ∈ N, Set.Ico (φ n) (φ n + 1)) :=
        (measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ico)).symm
    _ ≤ volume B := measure_mono (Set.iUnion₂_subset hB)

/-- Chebyshev's inequality applied to (2.2): the points `u ∈ [Z, 2Z]` where
`(ψ(u+ϖu) - ψ(u) - ϖu)² ≥ ε` have measure at most `K / ε`, if the mean square is at most `K`. -/
lemma volume_bad_le (Z ϖ ε K : ℝ) (hZ : 0 ≤ Z) (hϖ : 0 ≤ ϖ) (hϖ1 : ϖ ≤ 1) (hε : 0 < ε)
    (hint : ∫ u in Z..(2 * Z), (psi (u + ϖ * u) - psi u - ϖ * u) ^ 2 ≤ K) :
    volume {u | u ∈ Set.Icc Z (2 * Z) ∧ ε ≤ (psi (u + ϖ * u) - psi u - ϖ * u) ^ 2} ≤
      ENNReal.ofReal (K / ε) := by
  set f : ℝ → ℝ := fun u => (psi (u + ϖ * u) - psi u - ϖ * u) ^ 2
  have hpm : Measurable psi := psi_mono.measurable
  have hmeas : Measurable f :=
    (((hpm.comp (by fun_prop)).sub hpm).sub (by fun_prop)).pow_const 2
  set M := 2 * psi (4 * Z) + 2 * Z
  have hbd : ∀ u ∈ Set.Icc Z (2 * Z), ‖f u‖ ≤ M ^ 2 := by
    intro u hu
    obtain ⟨hu1, hu2⟩ := hu
    have hA0 := psi_nonneg (u + ϖ * u)
    have hB0 := psi_nonneg u
    have hA1 : psi (u + ϖ * u) ≤ psi (4 * Z) := psi_mono (by nlinarith)
    have hB1 : psi u ≤ psi (4 * Z) := psi_mono (by linarith)
    have hC0 : 0 ≤ ϖ * u := by nlinarith
    have hC1 : ϖ * u ≤ 2 * Z := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith) (by linarith)
  have hint' : IntegrableOn f (Set.Icc Z (2 * Z)) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne hmeas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc hbd)
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Icc Z (2 * Z)))
    (ae_of_all _ fun u => sq_nonneg _) hint' ε
  have hset : {u | u ∈ Set.Icc Z (2 * Z) ∧ ε ≤ f u} = {u | ε ≤ f u} ∩ Set.Icc Z (2 * Z) := by
    ext u; simp [and_comm]
  have hfin : volume {u | u ∈ Set.Icc Z (2 * Z) ∧ ε ≤ f u} ≠ ⊤ :=
    (measure_mono (fun u hu => hu.1) |>.trans_lt measure_Icc_lt_top).ne
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc, ← hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)] at hM
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hε]
  linarith

end SF.Exc
