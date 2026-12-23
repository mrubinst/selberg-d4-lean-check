import SelbergFPRS.Euler.Mult
import SelbergFPRS.Primes
import SelbergOrthogonality.DivisorBound

/-!
# Lemma 7.2: the mass of the Euler product

With `x_p = p^{-κ}` and `b_p = |c_p| x_p + |c_p| x_p^3 + x_p^4`:
* `∑_p x_p^4 ≤ ∑_p p^{-3} ≤ 1/8 + 1/12 = 5/24` (a telescoping majorant; this replaces the bound
  `ζ(4κ) < 1.083` of the paper by a cruder one, which is still enough);
* every prime with `c_p ≠ 0` (block or variable) is `≥ 100`, so `x_p^2 ≤ 1/100`;
* `∑_p |c_p| x_p ≤ 1/4 + 1/100`: the variable part is `≤ δ ≤ 1/4`, the block part is
  `≤ P^{β-κ} ≤ 1/100` for large `Y` ((7.5)).
Hence `∑_p b_p ≤ B0 = (101/100)(26/100) + 5/24 < 1/2`, and
`∑_n |a(n)| n^{-κ} ≤ ∏_p (1 - b_p)^{-1} ≤ (1 - B0)^{-1} < 2`, (7.9).
The sup part of `‖z(c)‖_in` uses `|a(n)| ≤ d(n)^4 ≪ n^{1/500}` (Gu–Iskander's `divisor_bound`).
-/

noncomputable section
open Real Finset Filter

namespace SF
namespace EulerAux

/-! ### Powers of `x_p` -/

/-- `x_p^2 = p^{-2κ} ≤ 1/100` for `p ≥ 100`. -/
lemma xw_sq_le {p : ℕ} (hp : 100 ≤ p) : xw p ^ 2 ≤ 1 / 100 := by
  have h1 : (100 : ℝ) ≤ p := by exact_mod_cast hp
  rw [xw_pow]
  calc (p : ℝ) ^ (-κ * ((2 : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold κ; norm_num)
    _ = 1 / p := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h1

/-- `x_p^4 = p^{-4κ} ≤ p^{-3}`. -/
lemma xw4_le {p : ℕ} (hp : 1 ≤ p) : xw p ^ 4 ≤ 1 / (p : ℝ) ^ 3 := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  rw [xw_pow]
  calc (p : ℝ) ^ (-κ * ((4 : ℕ) : ℝ)) ≤ (p : ℝ) ^ (-((3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by unfold κ; norm_num)
    _ = 1 / (p : ℝ) ^ 3 := by rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]

/-! ### `∑_p p^{-3} ≤ 5/24`: a telescoping majorant -/

/-- Majorant of `p^{-3}`: `1/8` at `2`, `1/((n-1) n (n+1))` for `n ≥ 3`. -/
def phi (n : ℕ) : ℝ :=
  if n = 2 then 1 / 8 else if 3 ≤ n then 1 / (((n : ℝ) - 1) * n * ((n : ℝ) + 1)) else 0

lemma phi_nonneg (n : ℕ) : 0 ≤ phi n := by
  unfold phi
  split_ifs with h1 h2
  · norm_num
  · have : (3 : ℝ) ≤ n := by exact_mod_cast h2
    have : 0 < ((n : ℝ) - 1) * n * ((n : ℝ) + 1) := by
      have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      positivity
    exact div_nonneg zero_le_one this.le
  · exact le_rfl

lemma phi_sum (m : ℕ) :
    ∑ n ∈ range (m + 3), phi n = 1 / 8 + 1 / 2 * (1 / 6 - 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3))) := by
  induction m with
  | zero => norm_num [sum_range_succ, phi]
  | succ m ih =>
    rw [show m + 1 + 3 = (m + 3) + 1 by ring, sum_range_succ, ih]
    have h : phi (m + 3) = 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
      unfold phi
      rw [if_neg (by omega), if_pos (by omega)]
      push_cast; ring_nf
    rw [h]; push_cast
    field_simp
    ring

lemma phi_sum_le (M : ℕ) : ∑ n ∈ range M, phi n ≤ 5 / 24 := by
  calc ∑ n ∈ range M, phi n ≤ ∑ n ∈ range (M + 3), phi n :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
          (fun i _ _ => phi_nonneg i)
    _ = 1 / 8 + 1 / 2 * (1 / 6 - 1 / (((M : ℝ) + 2) * ((M : ℝ) + 3))) := phi_sum M
    _ ≤ 5 / 24 := by
      have : 0 ≤ 1 / (((M : ℝ) + 2) * ((M : ℝ) + 3)) := by positivity
      linarith

lemma xw4_le_phi {p : ℕ} (hp : p.Prime) : xw p ^ 4 ≤ phi p := by
  refine (xw4_le hp.one_lt.le).trans ?_
  have h2 := hp.two_le
  unfold phi
  by_cases h : p = 2
  · subst h; norm_num
  · rw [if_neg h, if_pos (by omega)]
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hpos : 0 < ((p : ℝ) - 1) * p * ((p : ℝ) + 1) := by
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
    apply one_div_le_one_div_of_le hpos
    have e : ((p : ℝ) - 1) * p * ((p : ℝ) + 1) = (p : ℝ) ^ 3 - p := by ring
    rw [e]; linarith

lemma sum_xw4_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : ∑ p ∈ S, xw p ^ 4 ≤ 5 / 24 := by
  calc ∑ p ∈ S, xw p ^ 4 ≤ ∑ p ∈ S, phi p := sum_le_sum (fun p hp => xw4_le_phi (hS p hp))
    _ ≤ ∑ n ∈ range (S.sup id + 1), phi n :=
        sum_le_sum_of_subset_of_nonneg (subset_range_sup_succ S) (fun i _ _ => phi_nonneg i)
    _ ≤ 5 / 24 := phi_sum_le _

/-! ### `∑_p b_p ≤ B0 < 1/2` -/

/-- The bound for `∑_p b_p`. -/
def B0 : ℝ := 101 / 100 * (26 / 100) + 5 / 24

lemma B0_lt : B0 < 1 / 2 := by unfold B0; norm_num

lemma inv_B0_lt : 1 / (1 - B0) < 2 := by unfold B0; norm_num

lemma bsum_le (t : ℕ → ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hbig : ∀ p ∈ S, t p ≠ 0 → 100 ≤ p) (hsum : ∑ p ∈ S, |t p| * xw p ≤ 26 / 100) :
    ∑ p ∈ S, bloc (t p) (xw p) ≤ B0 := by
  have h : ∀ p ∈ S, bloc (t p) (xw p) ≤ 101 / 100 * (|t p| * xw p) + xw p ^ 4 := by
    intro p hp
    by_cases ht : t p = 0
    · simp [bloc, ht]
    · have h2 := xw_sq_le (hbig p hp ht)
      have hx := xw_nonneg p
      have ha := abs_nonneg (t p)
      have : |t p| * xw p ^ 3 ≤ |t p| * xw p * (1 / 100) := by
        rw [show |t p| * xw p ^ 3 = |t p| * xw p * xw p ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg ha hx)
      unfold bloc; linarith
  calc ∑ p ∈ S, bloc (t p) (xw p) ≤ ∑ p ∈ S, (101 / 100 * (|t p| * xw p) + xw p ^ 4) :=
        sum_le_sum h
    _ = 101 / 100 * ∑ p ∈ S, |t p| * xw p + ∑ p ∈ S, xw p ^ 4 := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ B0 := by have := sum_xw4_le S hS; unfold B0; linarith

/-! ### Large `Y` -/

/-- The conditions on `Y` used for Lemma 7.2 and Theorem 1.2 (iv). -/
def Good (Y : ℕ) : Prop :=
  (∀ q ∈ block Y, q.Prime ∧ Pr Y < q ∧ (q : ℝ) ≤ 2 * Pr Y ∧ q < Y) ∧ (100 : ℝ) ≤ Pr Y ∧
    Pr Y ^ (β - κ) ≤ 1 / 100 ∧ 100 ≤ Y

lemma Pr_tendsto : Tendsto Pr atTop atTop := by
  show Tendsto (fun Y : ℕ => (Y : ℝ) ^ ((4 : ℝ) / 5)) atTop atTop
  exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_natCast_atTop_atTop

lemma good_eventually : ∀ᶠ Y : ℕ in atTop, Good Y := by
  have h1 : ∀ᶠ Y : ℕ in atTop, (100 : ℝ) ≤ Pr Y := Pr_tendsto.eventually_ge_atTop 100
  have h2 : ∀ᶠ Y : ℕ in atTop, Pr Y ^ (β - κ) < 1 / 100 := by
    have hneg : β - κ = -(κ - β) := by ring
    have : Tendsto (fun Y : ℕ => Pr Y ^ (-(κ - β))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by unfold κ β; norm_num)).comp Pr_tendsto
    rw [hneg]
    exact this.eventually_lt_const (by norm_num)
  filter_upwards [block_mem, h1, h2, eventually_ge_atTop 100] with Y hb h1 h2 h3
  exact ⟨hb, h1, h2.le, h3⟩

/-- (7.5): the block part of `∑ |c_p| p^{-κ}` is `≤ P^{β-κ} ≤ 1/100`. -/
lemma plant_sum_le {Y : ℕ} (hY : Good Y) (S : Finset ℕ) :
    ∑ p ∈ S, |cPlant Y p| * xw p ≤ 1 / 100 := by
  classical
  have hne : ∀ p ∈ S, |cPlant Y p| * xw p ≠ 0 → p ∈ block Y := by
    intro p _ h
    by_contra hp
    apply h
    simp [cPlant, hp]
  rw [← sum_filter_of_ne hne]
  have hsub : S.filter (· ∈ block Y) ⊆ block Y := fun p hp => (mem_filter.1 hp).2
  refine (sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => mul_nonneg (abs_nonneg _) (xw_nonneg p))).trans ?_
  obtain ⟨hb, h100, hpow, -⟩ := hY
  have hP0 : 0 < Pr Y := by linarith
  have hterm : ∀ q ∈ block Y, |cPlant Y q| * xw q ≤
      Pr Y ^ β / ((block Y).card : ℝ) * Pr Y ^ (-κ) := by
    intro q hq
    have hc : |cPlant Y q| = Pr Y ^ β / ((block Y).card : ℝ) := by
      rw [cPlant, if_pos hq, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (Real.rpow_nonneg hP0.le _) (Nat.cast_nonneg _))]
    rw [hc]
    refine mul_le_mul_of_nonneg_left ?_
      (div_nonneg (Real.rpow_nonneg hP0.le _) (Nat.cast_nonneg _))
    exact Real.rpow_le_rpow_of_nonpos hP0 (hb q hq).2.1.le (by unfold κ; norm_num)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  rcases eq_or_ne (block Y).card 0 with h0 | h0
  · rw [h0]; simp
  · have hN : ((block Y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    calc ((block Y).card : ℝ) * (Pr Y ^ β / ((block Y).card : ℝ) * Pr Y ^ (-κ))
        = Pr Y ^ β * Pr Y ^ (-κ) := by field_simp
      _ = Pr Y ^ (β - κ) := by rw [← Real.rpow_add hP0, ← sub_eq_add_neg]
      _ ≤ 1 / 100 := hpow

/-- `∑_{p ∈ S} |c_p| p^{-κ} ≤ 1/4 + 1/100` for all coefficients (block and variable). -/
lemma tot_sum_le {Y : ℕ} (hY : Good Y) {δ : ℝ} (hδ : δ ≤ 1 / 4) {c : ℕ → ℝ}
    (hc : Admissible Y δ c) (S : Finset ℕ) :
    ∑ p ∈ S, |cTot Y c p| * xw p ≤ 26 / 100 := by
  have h1 := plant_sum_le hY S
  have h2 : ∑ p ∈ S, |c p| * xw p ≤ wnorm c :=
    hc.2.1.sum_le_tsum S (fun i _ => mul_nonneg (abs_nonneg _) (xw_nonneg i))
  have h3 : ∑ p ∈ S, |cTot Y c p| * xw p ≤
      ∑ p ∈ S, |cPlant Y p| * xw p + ∑ p ∈ S, |c p| * xw p := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (xw_nonneg p)
  linarith [hc.2.2.2]

/-- Every prime with a nonzero coefficient is `≥ 100`. -/
lemma tot_big {Y : ℕ} (hY : Good Y) {δ : ℝ} {c : ℕ → ℝ} (hc : Admissible Y δ c) (p : ℕ)
    (hp : cTot Y c p ≠ 0) : 100 ≤ p := by
  by_cases hb : p ∈ block Y
  · have h1 := (hY.1 p hb).2.1
    have h100 := hY.2.1
    have : (100 : ℝ) < p := by linarith
    exact_mod_cast this.le
  · have hpl : cPlant Y p = 0 := by simp [cPlant, hb]
    have hcp : c p ≠ 0 := by simpa [cTot, hpl] using hp
    have := (hc.1 p hcp).2
    have := hY.2.2.2
    omega

lemma tot_abs_le {Y : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 4) {c : ℕ → ℝ} (hc : Admissible Y δ c)
    (hpl : ∀ q, |cPlant Y q| ≤ δ) (n : ℕ) : |cTot Y c n| ≤ 1 := by
  have := abs_add_le (cPlant Y n) (c n)
  have := hpl n
  have := hc.2.2.1 n
  simp only [cTot]
  linarith

lemma wterm_nonneg (z : ℕ → ℝ) (n : ℕ) : 0 ≤ |z n| * (n : ℝ) ^ (-κ) :=
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Lemma 7.2. -/
theorem mass_bound_aux : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ Y : ℕ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    ∀ c : ℕ → ℝ, Admissible Y δ c → (∀ q, |cPlant Y q| ≤ δ) →
      WSummable (eulerCoeff (cTot Y c)) ∧ wnorm (eulerCoeff (cTot Y c)) < 2 ∧
      InBounded (zIn Y c) ∧ innorm (zIn Y c) ≤ C₀ := by
  obtain ⟨C, hC, hd⟩ := Selberg.divisor_bound (ε := 1 / 2000) (by norm_num)
  refine ⟨5 / 2 + C ^ 4, by positivity, ?_⟩
  filter_upwards [good_eventually] with Y hY δ hδ0 hδ c hc hpl
  have hct := tot_abs_le hδ hc hpl
  have hB : ∀ M, ∑ p ∈ PB M, bloc (cTot Y c p) (xw p) ≤ B0 := fun M =>
    bsum_le _ _ (fun p hp => PB_prime p hp) (fun p _ hp => tot_big hY hc p hp)
      (tot_sum_le hY hδ hc _)
  have hpart : ∀ M, ∑ n ∈ range M, |eulerCoeff (cTot Y c) n| * (n : ℝ) ^ (-κ) ≤
      1 / (1 - B0) := fun M => euler_partial_le _ M (by linarith [B0_lt]) (hB M)
  have hsa : WSummable (eulerCoeff (cTot Y c)) :=
    summable_of_sum_range_le (wterm_nonneg _) hpart
  have hwa : wnorm (eulerCoeff (cTot Y c)) ≤ 1 / (1 - B0) :=
    Real.tsum_le_of_sum_range_le (wterm_nonneg _) hpart
  -- the input `z(c) = a - c`
  have hzle : ∀ n, |zIn Y c n| * (n : ℝ) ^ (-κ) ≤
      |eulerCoeff (cTot Y c) n| * (n : ℝ) ^ (-κ) + |c n| * (n : ℝ) ^ (-κ) := by
    intro n
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsz : WSummable (zIn Y c) := (hsa.add hc.2.1).of_nonneg_of_le (wterm_nonneg _) hzle
  have hwz : wnorm (zIn Y c) ≤ wnorm (eulerCoeff (cTot Y c)) + wnorm c := by
    unfold wnorm
    rw [← Summable.tsum_add hsa hc.2.1]
    exact Summable.tsum_le_tsum hzle hsz (hsa.add hc.2.1)
  -- the sup part: `|a(n)| ≤ d(n)^4 ≤ C^4 n^{1/500}`
  have hsup : ∀ n : ℕ, |zIn Y c n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) ≤ C ^ 4 + 1 / 4 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]; positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hr0 : 0 ≤ (n : ℝ) ^ (-(1 / 500 : ℝ)) := Real.rpow_nonneg hn0.le _
    have hr1 : (n : ℝ) ^ (-(1 / 500 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
    have ha1 : |eulerCoeff (cTot Y c) n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) ≤ C ^ 4 := by
      have h1 : |eulerCoeff (cTot Y c) n| ≤ (C * (n : ℝ) ^ (1 / 2000 : ℝ)) ^ 4 :=
        (ec_abs_le _ hct n).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hd n) 4)
      have h2 : (C * (n : ℝ) ^ (1 / 2000 : ℝ)) ^ 4 * (n : ℝ) ^ (-(1 / 500 : ℝ)) = C ^ 4 := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2000 : ℝ)) 4,
          ← Real.rpow_mul hn0.le, mul_assoc, ← Real.rpow_add hn0]
        norm_num
      calc |eulerCoeff (cTot Y c) n| * (n : ℝ) ^ (-(1 / 500 : ℝ))
          ≤ (C * (n : ℝ) ^ (1 / 2000 : ℝ)) ^ 4 * (n : ℝ) ^ (-(1 / 500 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 hr0
        _ = C ^ 4 := h2
    have hc1 : |c n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) ≤ 1 / 4 := by
      calc |c n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) ≤ δ * 1 :=
            mul_le_mul (hc.2.2.1 n) hr1 hr0 (by linarith)
        _ ≤ 1 / 4 := by linarith
    calc |zIn Y c n| * (n : ℝ) ^ (-(1 / 500 : ℝ))
        ≤ |eulerCoeff (cTot Y c) n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) +
            |c n| * (n : ℝ) ^ (-(1 / 500 : ℝ)) := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (abs_sub _ _) hr0
      _ ≤ C ^ 4 + 1 / 4 := add_le_add ha1 hc1
  have hB2 := inv_B0_lt
  refine ⟨hsa, by linarith, ⟨hsz, ⟨C ^ 4 + 1 / 4, ?_⟩⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hsup n
  · unfold innorm
    have := ciSup_le hsup
    linarith [hc.2.2.2]

end EulerAux
end SF
