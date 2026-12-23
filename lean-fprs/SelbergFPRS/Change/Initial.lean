import SelbergFPRS.Change.Diff

/-!
# Change module: the initial trial `c = 0` pointwise (second part of Lemma 8.2)

With `G₀` the majorant of the proof of Lemma 8.2 (`G₀(q) = 1`, `G₀(q^j) = 4 binom(j+7,7)` on the
block, `1_{4 ∣ j}` elsewhere) and `μ ≥ max |c_q|` on the block:
`|z(0)_n| ≤ 1_{n = k⁴} + μ G₀(n) + G₀(n) 1_{q³ ∣ n, q > P}` for `n ≥ Y`.
-/

noncomputable section
open Real Finset
open scoped Classical

namespace SF
namespace ChangeAux

/-- Hypotheses for the initial trial. -/
structure Setup0 (Y : ℕ) (μ : ℝ) : Prop where
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hpl : ∀ q, |cPlant Y q| ≤ μ
  hblock : ∀ q ∈ block Y, q.Prime ∧ Pr Y < q ∧ (q : ℝ) ≤ 2 * Pr Y ∧ q < Y
  hbsum : ∑ q ∈ block Y, xw q ≤ 1

/-- Membership in the block, as a predicate. -/
def inB (Y : ℕ) (p : ℕ) : Prop := p ∈ block Y

/-- The majorant `G₀`. -/
def G0 (Y : ℕ) : ℕ → ℕ → ℝ := gloc (inB Y) (fun _ => 1)

lemma exists_fourth' {n : ℕ} (hn : n ≠ 0) (h4 : ∀ p ∈ n.primeFactors, 4 ∣ n.factorization p) :
    ∃ k : ℕ, n = k ^ 4 := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 4), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization, ← prod_pow]
  refine prod_congr rfl fun p hp => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h4 p hp)]

lemma fourthInd_of_eq {n k : ℕ} (h : n = k ^ 4) : fourthInd n = 1 := by
  unfold fourthInd
  rw [if_pos ⟨k, mem_range.2 (by rw [h]; exact Nat.lt_succ_of_le (Nat.le_self_pow (by norm_num) k)),
    h.symm⟩]

lemma cTot_zero (Y : ℕ) : cTot Y 0 = cPlant Y := by funext p; simp [cTot]

namespace Setup0

variable {Y : ℕ} {μ : ℝ} (hs : Setup0 Y μ)
include hs

lemma G0_locMaj : LocMaj (Pr Y) (inB Y) (G0 Y) := by
  refine gloc_locMaj _ _ _ (fun _ => zero_le_one) (fun _ => one_le_two)
    (fun p hp _ => (hs.hblock p hp).2.1) (fun F => ?_)
  refine le_trans (sum_le_sum fun p _ => (one_mul (xw p)).le) ?_
  refine le_trans ?_ (hs.hbsum.trans (by norm_num : (1 : ℝ) ≤ 5))
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp; exact (mem_filter.1 hp).2.1
  · intro i _ _; exact xw_nonneg i

lemma z0_le {n : ℕ} (hn0 : n ≠ 0) :
    (if (Y : ℝ) ≤ n then |zIn Y 0 n| else 0) ≤
      fourthInd n + μ * mf (G0 Y) n + mf (G0 Y) n * cubeInd (Pr Y) n := by
  have hloc := hs.G0_locMaj
  have hg0 := mf_nonneg hloc.nonneg n
  have hf0 := fourthInd_nonneg n
  have hc0 := cubeInd_nonneg (Pr Y) n
  have hμ0 := hs.hμ0
  have hR : 0 ≤ fourthInd n + μ * mf (G0 Y) n + mf (G0 Y) n * cubeInd (Pr Y) n := by positivity
  split_ifs with hYn
  swap; · exact hR
  have hz : zIn Y 0 n = eulerCoeff (cPlant Y) n := by simp [zIn, cTot_zero]
  rw [hz]
  by_cases hp : n.Prime
  · rw [euler_prime _ hp]
    have : n ∉ block Y := fun hb => by
      have := (hs.hblock n hb).2.2.2
      have : (n : ℝ) < Y := by exact_mod_cast this
      linarith
    simp [cPlant, this, hR]
  set S := n.primeFactors
  set u := fun p => localCoeff (eta p) (cPlant Y p) (n.factorization p)
  have he : eulerCoeff (cPlant Y) n = ∏ p ∈ S, u p := euler_eq_prod _ hn0
  rw [he]
  have hj : ∀ p ∈ S, 1 ≤ n.factorization p := fun p hp' =>
    (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp')
  have hpl0 : ∀ p, p ∉ block Y → cPlant Y p = 0 := fun p h => by simp [cPlant, h]
  by_cases hA : ∃ p ∈ S, p ∉ block Y ∧ ¬ 4 ∣ n.factorization p
  · obtain ⟨p, hpS, hb, h4⟩ := hA
    have : u p = 0 := by simp only [u, hpl0 p hb]; exact fprs_lc0_eq_zero p h4
    rw [prod_eq_zero hpS this, abs_zero]; exact hR
  push_neg at hA
  have hu1 : ∀ p ∈ S, |u p| ≤ G0 Y p (n.factorization p) := by
    intro p hp'
    have hj0 : n.factorization p ≠ 0 := by have := hj p hp'; omega
    by_cases hb : p ∈ block Y
    · simp only [u, G0, gloc, inB, hb, if_true, hj0, if_false]
      split_ifs with h1
      · rw [h1, localCoeff_one]; exact (hs.hpl p).trans hs.hμ1
      · have ht : |cPlant Y p| ≤ 1 := (hs.hpl p).trans hs.hμ1
        have := localCoeff_abs_le (eta_isSign p) ht (n.factorization p)
        have := choose3_le_choose7 (n.factorization p)
        have : (0 : ℝ) ≤ ((n.factorization p + 7).choose 7 : ℝ) := by positivity
        linarith
    · simp only [u, G0, gloc, inB, hb, if_false, hj0, hpl0 p hb, if_pos (hA p hp' hb)]
      exact fprs_lc0_abs_le_one p _
  by_cases hB : ∃ q ∈ S, q ∈ block Y ∧ 3 ≤ n.factorization q
  · obtain ⟨q, hqS, hqb, h3⟩ := hB
    have hc1 : cubeInd (Pr Y) n = 1 := by
      unfold cubeInd; rw [if_pos ⟨q, hqS, (hs.hblock q hqb).2.1, h3⟩]
    have : |∏ p ∈ S, u p| ≤ mf (G0 Y) n := by
      rw [mf_eq_prod' _ hn0]; exact abs_prod_le_prod S u _ hu1
    rw [hc1, mul_one]
    have : 0 ≤ μ * mf (G0 Y) n := by positivity
    linarith
  push_neg at hB
  by_cases hC : ∀ p ∈ S, p ∉ block Y
  · have h4 : ∀ p ∈ S, 4 ∣ n.factorization p := fun p hp' => hA p hp' (hC p hp')
    obtain ⟨k, hk⟩ := exists_fourth' hn0 h4
    -- Lemma 13.2: `|a(k⁴)| = |λ(k)| ≤ 1` (in d4, `a(k⁴) = 1`).
    have : |∏ p ∈ S, u p| ≤ 1 := by
      rw [abs_prod]
      refine prod_le_one₀ (fun p _ => abs_nonneg _) fun p hp' => ?_
      simp only [u, hpl0 p (hC p hp')]
      exact fprs_lc0_abs_le_one p _
    rw [fourthInd_of_eq hk]
    have : 0 ≤ μ * mf (G0 Y) n := by positivity
    have := mul_nonneg hg0 hc0
    linarith
  push_neg at hC
  obtain ⟨q, hqS, hqb⟩ := hC
  -- one block factor `≤ μ`, the others `≤ 1`, and `G₀(n) ≥ 1`
  have hle1 : ∀ p ∈ S, |u p| ≤ 1 := by
    intro p hp'
    by_cases hb : p ∈ block Y
    · have hv := hB p hp' hb
      have ht : |cPlant Y p| ≤ 1 := (hs.hpl p).trans hs.hμ1
      rcases (show n.factorization p = 1 ∨ n.factorization p = 2 by
        have := hj p hp'; omega) with h | h
      · simp only [u, h, localCoeff_one]; exact ht
      · simp only [u, h, localCoeff_two, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) ht
    · simp only [u, hpl0 p hb]; exact fprs_lc0_abs_le_one p _
  have huq : |u q| ≤ μ := by
    have ht : |cPlant Y q| ≤ μ := hs.hpl q
    rcases (show n.factorization q = 1 ∨ n.factorization q = 2 by
      have := hj q hqS; have := hB q hqS hqb; omega) with h | h
    · simp only [u, h, localCoeff_one]; exact ht
    · simp only [u, h, localCoeff_two, abs_pow]
      calc |cPlant Y q| ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
        _ ≤ μ := by nlinarith [hs.hμ1]
  have hG1 : 1 ≤ mf (G0 Y) n := by
    rw [mf_eq_prod' _ hn0]
    refine one_le_prod₀ fun p hp' => ?_
    have hj0 : n.factorization p ≠ 0 := by have := hj p hp'; omega
    by_cases hb : p ∈ block Y
    · simp only [G0, gloc, inB, hb, if_true, hj0, if_false]
      split_ifs
      · exact le_rfl
      · exact one_le_four_choose _
    · simp only [G0, gloc, inB, hb, if_false, hj0, if_pos (hA p hp' hb), le_refl]
  have : |∏ p ∈ S, u p| ≤ μ := by
    rw [← mul_prod_erase _ _ hqS, abs_mul]
    have h2 : |∏ p ∈ S.erase q, u p| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun p _ => abs_nonneg _) (fun p hp' => hle1 p (mem_of_mem_erase hp'))
    calc |u q| * |∏ p ∈ S.erase q, u p| ≤ μ * 1 :=
          mul_le_mul huq h2 (abs_nonneg _) hμ0
      _ = μ := mul_one μ
  have : μ ≤ μ * mf (G0 Y) n := le_mul_of_one_le_right hμ0 hG1
  have : 0 ≤ mf (G0 Y) n * cubeInd (Pr Y) n := by positivity
  linarith

end Setup0

end ChangeAux
end SF
