import SelbergFPRS.Change.Majorant
import SelbergFPRS.Primes
import SelbergFPRS.Euler

/-!
# Change module: the difference `w = z(c) - z(c')` pointwise (Lemma 7.3, (7.13)–(7.14))

Set-up of §7.3: two trial sequences `c, c'` in the box, `ε = ‖c - c'‖_pr > 0`, and the majorant
`g = gD` of (7.11): at a variable prime `q > Y`,
`g(q) = max(|c_q|/δ, |c'_q|/δ) + |c_q - c'_q|/ε` (a sum instead of the paper's maximum, `≤ 2`),
`g(q) = 1` on the block, `g(q^j) = 4 binom(j+7,7)` (`j ≥ 2`) at the primes of `𝒬`, and
`g(q^j) = 1_{4 ∣ j}` elsewhere.

Main results:
* `w_le_g`: `|w_n| ≤ ε g(n)` (7.13);
* `w_le_three`: `|w_n| ≤ T₁(n) + 2δε g(n) + ε g(n) 1_{q³ ∣ n, q > P}`, the three cases of the
  proofs of (7.17) and Lemma 8.2 (`T₁` collects `n = k⁴ q`, `k ≥ 2`, `q > Y`, with weight
  `|c_q - c'_q|`);
* `w_supp`: `w_n ≠ 0 → n > Y`.
-/

noncomputable section
open Real Finset
open scoped Classical

namespace SF
namespace ChangeAux

/-! ### Telescoping products -/

lemma abs_prod_le_prod (s : Finset ℕ) (v β : ℕ → ℝ) (hv : ∀ p ∈ s, |v p| ≤ β p) :
    |∏ p ∈ s, v p| ≤ ∏ p ∈ s, β p := by
  rw [abs_prod]; exact prod_le_prod₀ (fun p _ => abs_nonneg _) hv

/-- `|∏u - ∏v| ≤ ε ∏ (β + γ)` if `|u|, |v| ≤ β`, `|u - v| ≤ εγ`. -/
lemma prod_sub_le_A (s : Finset ℕ) (u v β γ : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ p ∈ s, |u p| ≤ β p) (hv : ∀ p ∈ s, |v p| ≤ β p)
    (huv : ∀ p ∈ s, |u p - v p| ≤ ε * γ p) (hγ : ∀ p ∈ s, 0 ≤ γ p) :
    |∏ p ∈ s, u p - ∏ p ∈ s, v p| ≤ ε * ∏ p ∈ s, (β p + γ p) := by
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | @insert a s has ih =>
    have hu' : ∀ p ∈ s, |u p| ≤ β p := fun p hp => hu p (mem_insert_of_mem hp)
    have hv' : ∀ p ∈ s, |v p| ≤ β p := fun p hp => hv p (mem_insert_of_mem hp)
    have ih' := ih hu' hv' (fun p hp => huv p (mem_insert_of_mem hp))
      (fun p hp => hγ p (mem_insert_of_mem hp))
    rw [prod_insert has, prod_insert has, prod_insert has]
    have hβa : 0 ≤ β a := (abs_nonneg _).trans (hu a (mem_insert_self a s))
    have hγa := hγ a (mem_insert_self a s)
    have hV : |∏ p ∈ s, v p| ≤ ∏ p ∈ s, (β p + γ p) :=
      (abs_prod_le_prod s v β hv').trans (prod_le_prod₀
        (fun p hp => (abs_nonneg _).trans (hv' p hp)) (fun p hp => by
          linarith [hγ p (mem_insert_of_mem hp)]))
    have hP0 : 0 ≤ ∏ p ∈ s, (β p + γ p) := (abs_nonneg _).trans hV
    calc |u a * ∏ p ∈ s, u p - v a * ∏ p ∈ s, v p|
        = |(u a - v a) * ∏ p ∈ s, v p + u a * (∏ p ∈ s, u p - ∏ p ∈ s, v p)| := by
          congr 1; ring
      _ ≤ |u a - v a| * |∏ p ∈ s, v p| + |u a| * |∏ p ∈ s, u p - ∏ p ∈ s, v p| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (ε * γ a) * ∏ p ∈ s, (β p + γ p) + β a * (ε * ∏ p ∈ s, (β p + γ p)) := by
          gcongr
          · exact huv a (mem_insert_self a s)
          · exact hu a (mem_insert_self a s)
      _ = ε * ((β a + γ a) * ∏ p ∈ s, (β p + γ p)) := by ring

/-- The `δ`-gaining telescoping bound used for cube-free `r` (7.14). -/
lemma prod_sub_le_B (s : Finset ℕ) (u v b : ℕ → ℝ) (e : ℕ → ℕ) {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε)
    (hu : ∀ p ∈ s, |u p| ≤ δ ^ e p * b p) (hv : ∀ p ∈ s, |v p| ≤ δ ^ e p * b p)
    (huv : ∀ p ∈ s, δ * |u p - v p| ≤ ε * e p * δ ^ e p * b p) :
    δ * |∏ p ∈ s, u p - ∏ p ∈ s, v p| ≤
      ε * ((∑ p ∈ s, e p : ℕ) : ℝ) * δ ^ (∑ p ∈ s, e p) * ∏ p ∈ s, b p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hu' : ∀ p ∈ s, |u p| ≤ δ ^ e p * b p := fun p hp => hu p (mem_insert_of_mem hp)
    have hv' : ∀ p ∈ s, |v p| ≤ δ ^ e p * b p := fun p hp => hv p (mem_insert_of_mem hp)
    have ih' := ih hu' hv' (fun p hp => huv p (mem_insert_of_mem hp))
    have hV : |∏ p ∈ s, v p| ≤ δ ^ (∑ p ∈ s, e p) * ∏ p ∈ s, b p := by
      refine (abs_prod_le_prod s v _ hv').trans (le_of_eq ?_)
      rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    have hua := hu a (mem_insert_self a s)
    have huva := huv a (mem_insert_self a s)
    have h0a : 0 ≤ δ ^ e a * b a := (abs_nonneg _).trans hua
    have h1a : 0 ≤ ε * e a * δ ^ e a * b a :=
      (mul_nonneg hδ (abs_nonneg _)).trans huva
    rw [prod_insert has, prod_insert has, prod_insert has, sum_insert has]
    calc δ * |u a * ∏ p ∈ s, u p - v a * ∏ p ∈ s, v p|
        = δ * |(u a - v a) * ∏ p ∈ s, v p + u a * (∏ p ∈ s, u p - ∏ p ∈ s, v p)| := by
          congr 2; ring
      _ ≤ δ * (|u a - v a| * |∏ p ∈ s, v p| + |u a| * |∏ p ∈ s, u p - ∏ p ∈ s, v p|) := by
          gcongr
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ = (δ * |u a - v a|) * |∏ p ∈ s, v p| + |u a| * (δ * |∏ p ∈ s, u p - ∏ p ∈ s, v p|) := by
          ring
      _ ≤ (ε * e a * δ ^ e a * b a) * (δ ^ (∑ p ∈ s, e p) * ∏ p ∈ s, b p) +
          (δ ^ e a * b a) * (ε * ((∑ p ∈ s, e p : ℕ) : ℝ) * δ ^ (∑ p ∈ s, e p) *
            ∏ p ∈ s, b p) := by
          gcongr
      _ = _ := by push_cast; rw [pow_add]; ring

lemma ldelta_le (l : ℕ) (hl : 2 ≤ l) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) :
    (l : ℝ) * δ ^ l ≤ 2 * δ ^ 2 := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hd : 0 ≤ δ ^ m := pow_nonneg hδ0 m
    push_cast
    rw [pow_succ]
    have : ((m : ℝ) + 1) * δ ≤ m := by nlinarith
    calc ((m : ℝ) + 1) * (δ ^ m * δ) = δ ^ m * (((m : ℝ) + 1) * δ) := by ring
      _ ≤ δ ^ m * m := mul_le_mul_of_nonneg_left this hd
      _ = m * δ ^ m := by ring
      _ ≤ _ := ih

/-! ### The set-up -/

/-- The hypotheses of §7.3 (for large `Y`). -/
structure Setup (Y : ℕ) (δ : ℝ) (c c' : ℕ → ℝ) : Prop where
  hδ : 0 < δ
  hδ4 : δ ≤ 1 / 4
  hc : Admissible Y δ c
  hc' : Admissible Y δ c'
  hpl : ∀ q, |cPlant Y q| ≤ δ
  hblock : ∀ q ∈ block Y, q.Prime ∧ Pr Y < q ∧ (q : ℝ) ≤ 2 * Pr Y ∧ q < Y
  hbsum : ∑ q ∈ block Y, xw q ≤ 1

/-- The primes of `𝒬`: the block and the primes above `Y`. -/
def inQ (Y : ℕ) (p : ℕ) : Prop := p ∈ block Y ∨ Y < p

/-- `g(q)` of (7.11). -/
def g1 (Y : ℕ) (δ ε : ℝ) (c c' : ℕ → ℝ) (p : ℕ) : ℝ :=
  if Y < p then max (|c p| / δ) (|c' p| / δ) + |c p - c' p| / ε else 1

/-- The majorant `g` of (7.11)–(7.12). -/
def gD (Y : ℕ) (δ ε : ℝ) (c c' : ℕ → ℝ) : ℕ → ℕ → ℝ := gloc (inQ Y) (g1 Y δ ε c c')

/-- `ε = ‖c - c'‖_pr`. -/
def epsD (c c' : ℕ → ℝ) : ℝ := prnorm (fun n => c n - c' n)

/-- `w = z(c) - z(c')`. -/
def wD (Y : ℕ) (c c' : ℕ → ℝ) (n : ℕ) : ℝ := zIn Y c n - zIn Y c' n

lemma Pr_le (Y : ℕ) : Pr Y ≤ Y := by
  unfold Pr
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  · have : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    calc (Y : ℝ) ^ ((4 : ℝ) / 5) ≤ (Y : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le this (by norm_num)
      _ = Y := Real.rpow_one _

lemma WSummable.sub'' {a b : ℕ → ℝ} (ha : WSummable a) (hb : WSummable b) :
    WSummable (fun n => a n - b n) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (Summable.add ha hb)
  · exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · show |a n - b n| * (n : ℝ) ^ (-κ) ≤ |a n| * (n : ℝ) ^ (-κ) + |b n| * (n : ℝ) ^ (-κ)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma partial_le_wnorm {z : ℕ → ℝ} (hz : WSummable z) (F : Finset ℕ) :
    ∑ p ∈ F, |z p| * xw p ≤ wnorm z :=
  hz.sum_le_tsum F (fun i _ => mul_nonneg (abs_nonneg _) (xw_nonneg i))

namespace Setup

variable {Y : ℕ} {δ : ℝ} {c c' : ℕ → ℝ} (hs : Setup Y δ c c')
include hs

lemma c_supp {n : ℕ} (h : c n ≠ 0) : n.Prime ∧ Y < n := hs.hc.1 n h
lemma c'_supp {n : ℕ} (h : c' n ≠ 0) : n.Prime ∧ Y < n := hs.hc'.1 n h

lemma c_zero_of_le {n : ℕ} (h : n ≤ Y) : c n = 0 := by
  by_contra h'; exact absurd (hs.c_supp h').2 (not_lt.2 h)
lemma c'_zero_of_le {n : ℕ} (h : n ≤ Y) : c' n = 0 := by
  by_contra h'; exact absurd (hs.c'_supp h').2 (not_lt.2 h)

lemma plant_zero {p : ℕ} (h : p ∉ block Y) : cPlant Y p = 0 := by simp [cPlant, h]

lemma not_block_of_gt {p : ℕ} (h : Y < p) : p ∉ block Y := fun hb =>
  absurd (hs.hblock p hb).2.2.2 (not_lt.2 h.le)

lemma loc_notQ {p : ℕ} (h : ¬ inQ Y p) : cTot Y c p = 0 ∧ cTot Y c' p = 0 := by
  simp only [inQ, not_or, not_lt] at h
  simp [cTot, hs.plant_zero h.1, hs.c_zero_of_le h.2, hs.c'_zero_of_le h.2]

lemma loc_gt {p : ℕ} (h : Y < p) : cTot Y c p = c p ∧ cTot Y c' p = c' p := by
  simp [cTot, hs.plant_zero (hs.not_block_of_gt h)]

lemma loc_block {p : ℕ} (h : p ∈ block Y) : cTot Y c p = cPlant Y p ∧ cTot Y c' p = cPlant Y p := by
  have hp : p ≤ Y := (hs.hblock p h).2.2.2.le
  simp [cTot, hs.c_zero_of_le hp, hs.c'_zero_of_le hp]

lemma loc_eq_of_le {p : ℕ} (h : p ≤ Y) : cTot Y c p = cTot Y c' p := by
  simp [cTot, hs.c_zero_of_le h, hs.c'_zero_of_le h]

lemma cTot_abs (p : ℕ) : |cTot Y c p| ≤ δ ∧ |cTot Y c' p| ≤ δ := by
  by_cases h : Y < p
  · rw [(hs.loc_gt h).1, (hs.loc_gt h).2]; exact ⟨hs.hc.2.2.1 p, hs.hc'.2.2.1 p⟩
  · rw [hs.loc_eq_of_le (not_lt.1 h)]
    simp only [cTot, hs.c'_zero_of_le (not_lt.1 h), add_zero, and_self]
    exact hs.hpl p

lemma d_bdd : BddAbove (Set.range fun n => |c n - c' n|) :=
  ⟨2 * δ, by
    rintro _ ⟨n, rfl⟩
    have := abs_sub (c n) (c' n)
    linarith [hs.hc.2.2.1 n, hs.hc'.2.2.1 n]⟩

lemma abs_d_le (n : ℕ) : |c n - c' n| ≤ epsD c c' :=
  (le_ciSup hs.d_bdd n).trans (le_max_left _ _)

lemma d_wsum : WSummable (fun n => c n - c' n) := WSummable.sub'' hs.hc.2.1 hs.hc'.2.1

lemma wnorm_d_le : wnorm (fun n => c n - c' n) ≤ epsD c c' := le_max_right _ _

/-! ### The local facts at the primes of `𝒬` -/

variable {ε : ℝ}

lemma g1_nonneg (hε : 0 < ε) (p : ℕ) : 0 ≤ g1 Y δ ε c c' p := by
  unfold g1; split_ifs
  · have := hs.hδ; positivity
  · norm_num

lemma g1_le_two (hε : ε = epsD c c') (hε0 : 0 < ε) (p : ℕ) : g1 Y δ ε c c' p ≤ 2 := by
  unfold g1; split_ifs
  · have h1 : |c p| / δ ≤ 1 := (div_le_one hs.hδ).2 (hs.hc.2.2.1 p)
    have h2 : |c' p| / δ ≤ 1 := (div_le_one hs.hδ).2 (hs.hc'.2.2.1 p)
    have h3 : |c p - c' p| / ε ≤ 1 := (div_le_one hε0).2 (hε ▸ hs.abs_d_le p)
    have := max_le h1 h2
    linarith
  · norm_num

lemma loc_Q (hε : ε = epsD c c') (hε0 : 0 < ε) {p : ℕ} (hQ : inQ Y p) :
    |cTot Y c p| ≤ δ * g1 Y δ ε c c' p ∧ |cTot Y c' p| ≤ δ * g1 Y δ ε c c' p ∧
    |cTot Y c p - cTot Y c' p| ≤ ε * g1 Y δ ε c c' p ∧ |cTot Y c p - cTot Y c' p| ≤ ε := by
  by_cases h : Y < p
  · rw [(hs.loc_gt h).1, (hs.loc_gt h).2]
    have hg : g1 Y δ ε c c' p = max (|c p| / δ) (|c' p| / δ) + |c p - c' p| / ε := by
      simp [g1, h]
    have hδ := hs.hδ
    have h3 : 0 ≤ |c p - c' p| / ε := by positivity
    have h4 : 0 ≤ max (|c p| / δ) (|c' p| / δ) := le_max_of_le_left (by positivity)
    refine ⟨?_, ?_, ?_, hε ▸ hs.abs_d_le p⟩
    · rw [hg]
      have : |c p| ≤ δ * (|c p| / δ) := by rw [mul_div_cancel₀ _ hδ.ne']
      have := mul_le_mul_of_nonneg_left (le_max_left (|c p| / δ) (|c' p| / δ)) hδ.le
      nlinarith
    · rw [hg]
      have : |c' p| ≤ δ * (|c' p| / δ) := by rw [mul_div_cancel₀ _ hδ.ne']
      have := mul_le_mul_of_nonneg_left (le_max_right (|c p| / δ) (|c' p| / δ)) hδ.le
      nlinarith
    · rw [hg]
      have : |c p - c' p| = ε * (|c p - c' p| / ε) := by rw [mul_div_cancel₀ _ hε0.ne']
      nlinarith
  · have hb : p ∈ block Y := hQ.resolve_right h
    rw [(hs.loc_block hb).1, (hs.loc_block hb).2]
    have hg : g1 Y δ ε c c' p = 1 := by simp [g1, h]
    rw [hg, sub_self, abs_zero, mul_one, mul_one]
    exact ⟨hs.hpl p, hs.hpl p, hε0.le, hε0.le⟩

/-! ### The majorant is a local majorant -/

lemma gD_locMaj (hε : ε = epsD c c') (hε0 : 0 < ε) : LocMaj (Pr Y) (inQ Y) (gD Y δ ε c c') := by
  refine gloc_locMaj _ _ _ (hs.g1_nonneg hε0) (hs.g1_le_two hε hε0) ?_ ?_
  · intro p hQ hp
    rcases hQ with hb | hY
    · exact (hs.hblock p hb).2.1
    · exact lt_of_le_of_lt (Pr_le Y) (by exact_mod_cast hY)
  · intro F
    have hδ := hs.hδ
    have key : ∀ p ∈ F.filter (fun p => inQ Y p ∧ p.Prime), g1 Y δ ε c c' p * xw p ≤
        (if p ∈ block Y then xw p else 0) + (|c p| * xw p) / δ + (|c' p| * xw p) / δ +
          (|c p - c' p| * xw p) / ε := by
      intro p hpF
      have hx := xw_nonneg p
      have e1 : 0 ≤ (|c p| * xw p) / δ := by positivity
      have e2 : 0 ≤ (|c' p| * xw p) / δ := by positivity
      have e3 : 0 ≤ (|c p - c' p| * xw p) / ε := by positivity
      by_cases h : Y < p
      · rw [if_neg (hs.not_block_of_gt h)]
        simp only [g1, h, if_true]
        have hm : max (|c p| / δ) (|c' p| / δ) ≤ |c p| / δ + |c' p| / δ :=
          max_le (by linarith [div_nonneg (abs_nonneg (c' p)) hδ.le])
            (by linarith [div_nonneg (abs_nonneg (c p)) hδ.le])
        have : (max (|c p| / δ) (|c' p| / δ) + |c p - c' p| / ε) * xw p ≤
            (|c p| / δ + |c' p| / δ + |c p - c' p| / ε) * xw p :=
          mul_le_mul_of_nonneg_right (by linarith) hx
        calc _ ≤ (|c p| / δ + |c' p| / δ + |c p - c' p| / ε) * xw p := this
          _ = _ := by ring
      · simp only [g1, h, if_false, one_mul]
        have hb : p ∈ block Y := ((mem_filter.1 hpF).2.1).resolve_right h
        rw [if_pos hb]; linarith
    calc ∑ p ∈ F.filter (fun p => inQ Y p ∧ p.Prime), g1 Y δ ε c c' p * xw p
        ≤ ∑ p ∈ F.filter (fun p => inQ Y p ∧ p.Prime),
            ((if p ∈ block Y then xw p else 0) + (|c p| * xw p) / δ + (|c' p| * xw p) / δ +
              (|c p - c' p| * xw p) / ε) := sum_le_sum key
      _ = (∑ p ∈ (F.filter (fun p => inQ Y p ∧ p.Prime)).filter (· ∈ block Y), xw p) +
            (∑ p ∈ F.filter (fun p => inQ Y p ∧ p.Prime), |c p| * xw p) / δ +
            (∑ p ∈ F.filter (fun p => inQ Y p ∧ p.Prime), |c' p| * xw p) / δ +
            (∑ p ∈ F.filter (fun p => inQ Y p ∧ p.Prime), |c p - c' p| * xw p) / ε := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter, sum_div, sum_div,
            sum_div]
      _ ≤ 1 + 1 + 1 + 1 := by
          gcongr
          · exact (sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2)
              (fun i _ _ => xw_nonneg i)).trans hs.hbsum
          · rw [div_le_one hδ]
            exact (partial_le_wnorm hs.hc.2.1 _).trans hs.hc.2.2.2
          · rw [div_le_one hδ]
            exact (partial_le_wnorm hs.hc'.2.1 _).trans hs.hc'.2.2.2
          · rw [div_le_one hε0]
            exact (partial_le_wnorm hs.d_wsum _).trans (hε ▸ hs.wnorm_d_le)
      _ ≤ 5 := by norm_num

end Setup

/-! ### The local coefficients at `c_p = 0` (Lemma 13.2)

By (13.4), `A_j(η, 0) = (-η)^{j/4} 1_{4 ∣ j}`. So at a prime with `c_p = 0` the local coefficient
vanishes unless `4 ∣ j`, and has modulus at most one: `a(k⁴) = λ(k)`, `|λ(k)| ≤ 1`. This replaces
d4's `A_j(0) = 1_{4 ∣ j}`; the proofs below use it only as this upper bound. -/

/-- (13.4): `|A_j(χ(p), 0)| ≤ 1_{4 ∣ j}`. -/
lemma fprs_lc0_abs_le (p j : ℕ) : |localCoeff (eta p) 0 j| ≤ if 4 ∣ j then 1 else 0 := by
  rw [localCoeff_at_zero]
  split_ifs
  · rw [abs_pow, abs_neg]
    refine pow_le_one₀ (abs_nonneg _) ?_
    rcases eta_isSign p with h | h | h <;> rw [h] <;> norm_num
  · simp

/-- `|a(k⁴)| ≤ 1` at the local level. -/
lemma fprs_lc0_abs_le_one (p j : ℕ) : |localCoeff (eta p) 0 j| ≤ 1 :=
  (fprs_lc0_abs_le p j).trans (by split_ifs <;> norm_num)

lemma fprs_lc0_eq_zero (p : ℕ) {j : ℕ} (h : ¬ 4 ∣ j) : localCoeff (eta p) 0 j = 0 := by
  rw [localCoeff_at_zero, if_neg h]

/-! ### Euler coefficients as products -/

lemma euler_eq_mf (t : ℕ → ℝ) : eulerCoeff t = mf (fun p k => localCoeff (eta p) (t p) k) := by
  funext n; rfl

lemma euler_eq_prod (t : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    eulerCoeff t n = ∏ p ∈ n.primeFactors, localCoeff (eta p) (t p) (n.factorization p) := by
  rw [euler_eq_mf, mf_eq_prod' _ hn]

lemma euler_prime (t : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : eulerCoeff t p = t p := by
  rw [euler_eq_mf, mf_prime _ hp (localCoeff_zero _ _), localCoeff_one]

/-- `n = k⁴ q` from the factorization. -/
lemma exists_fourth {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors) (h1 : n.factorization q = 1)
    (h4 : ∀ p ∈ n.primeFactors.erase q, 4 ∣ n.factorization p) :
    ∃ k : ℕ, n = k ^ 4 * q ∧ k ≠ 0 := by
  refine ⟨∏ p ∈ n.primeFactors.erase q, p ^ (n.factorization p / 4), ?_, ?_⟩
  · have hn' : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization]
    conv_lhs => rw [hn', ← mul_prod_erase _ _ hq, h1, pow_one]
    rw [mul_comm, ← prod_pow]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_mul, Nat.div_mul_cancel (h4 p hp)]
  · rw [prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).ne_zero

lemma T1_ge (Y : ℕ) (d : ℕ → ℝ) {n k q : ℕ} (hn : n = k ^ 4 * q) (hk : 2 ≤ k) (hq : q.Prime)
    (hYq : Y < q) : |d q| ≤ T1 Y d n := by
  have hn0 : n ≠ 0 := by rw [hn]; exact mul_ne_zero (pow_ne_zero _ (by omega)) hq.ne_zero
  have hkn : k ≤ n := by
    rw [hn]
    calc k ≤ k ^ 4 := Nat.le_self_pow (by norm_num) k
      _ ≤ k ^ 4 * q := Nat.le_mul_of_pos_right _ hq.pos
  have hqn : q ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) 4)
  unfold T1
  have hin : ∀ k' ∈ Icc 2 n, 0 ≤ ∑ q' ∈ range (n + 1),
      (if n = k' ^ 4 * q' ∧ q'.Prime ∧ Y < q' then |d q'| else 0) :=
    fun k' _ => sum_nonneg fun q' _ => by split_ifs <;> simp
  refine le_trans ?_ (single_le_sum hin (mem_Icc.2 ⟨hk, hkn⟩))
  refine le_trans ?_ (single_le_sum (f := fun q' => if n = k ^ 4 * q' ∧ q'.Prime ∧ Y < q'
    then |d q'| else 0) (fun q' _ => by split_ifs <;> simp) (mem_range.2 (by omega : q < n + 1)))
  simp [hn, hq, hYq]

lemma T1_nonneg (Y : ℕ) (d : ℕ → ℝ) (n : ℕ) : 0 ≤ T1 Y d n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> simp

/-! ### The pointwise bounds -/

namespace Setup

variable {Y : ℕ} {δ : ℝ} {c c' : ℕ → ℝ} (hs : Setup Y δ c c')
include hs

lemma w_prime {n : ℕ} (hn : n.Prime) : wD Y c c' n = 0 := by
  simp only [wD, zIn, euler_prime _ hn, cTot]; ring

lemma w_nonprime {n : ℕ} (hn : ¬ n.Prime) :
    wD Y c c' n = eulerCoeff (cTot Y c) n - eulerCoeff (cTot Y c') n := by
  have h1 : c n = 0 := by by_contra h; exact hn (hs.c_supp h).1
  have h2 : c' n = 0 := by by_contra h; exact hn (hs.c'_supp h).1
  simp [wD, zIn, h1, h2]

lemma w_zero : wD Y c c' 0 = 0 := by
  simp [wD, zIn, eulerCoeff_zero, hs.c_zero_of_le (Nat.zero_le Y),
    hs.c'_zero_of_le (Nat.zero_le Y)]

/-- If no prime factor of `n` exceeds `Y`, then `w_n = 0`. -/
lemma w_supp {n : ℕ} (h : wD Y c c' n ≠ 0) : Y < n := by
  by_contra hle
  push_neg at hle
  apply h
  rcases eq_or_ne n 0 with rfl | hn0
  · exact hs.w_zero
  by_cases hp : n.Prime
  · exact hs.w_prime hp
  rw [hs.w_nonprime hp, euler_eq_prod _ hn0, euler_eq_prod _ hn0, sub_eq_zero]
  refine prod_congr rfl fun p hp' => ?_
  rw [hs.loc_eq_of_le ((Nat.le_of_mem_primeFactors hp').trans hle)]

variable {ε : ℝ}

/-- The local estimate behind (7.13). -/
lemma local_A (hε : ε = epsD c c') (hε0 : 0 < ε) {p : ℕ} (j : ℕ) (hj : 1 ≤ j) :
    max |localCoeff (eta p) (cTot Y c p) j| |localCoeff (eta p) (cTot Y c' p) j| +
      |localCoeff (eta p) (cTot Y c p) j - localCoeff (eta p) (cTot Y c' p) j| / ε ≤
        gD Y δ ε c c' p j := by
  have hj0 : j ≠ 0 := by omega
  by_cases hQ : inQ Y p
  · obtain ⟨ha, ha', hd, hd'⟩ := hs.loc_Q hε hε0 hQ
    obtain ⟨hb, hb'⟩ := hs.cTot_abs p
    have hδ1 : δ ≤ 1 := hs.hδ4.trans (by norm_num)
    by_cases h1 : j = 1
    · subst h1
      simp only [gD, gloc, hQ, if_true, one_ne_zero, if_false, localCoeff_one]
      by_cases hY : Y < p
      · rw [(hs.loc_gt hY).1, (hs.loc_gt hY).2]
        simp only [g1, hY, if_true]
        have e1 : |c p| ≤ |c p| / δ := le_div_self (abs_nonneg _) hs.hδ hδ1
        have e2 : |c' p| ≤ |c' p| / δ := le_div_self (abs_nonneg _) hs.hδ hδ1
        have := max_le_max e1 e2
        linarith
      · have hb0 : p ∈ block Y := hQ.resolve_right hY
        rw [(hs.loc_block hb0).1, (hs.loc_block hb0).2]
        simp only [g1, hY, if_false, sub_self, abs_zero, zero_div, add_zero, max_self]
        linarith [hs.hpl p, hs.hδ4]
    · simp only [gD, gloc, hQ, if_true, hj0, h1, if_false]
      have hA := localCoeff_abs_le (eta_isSign p) (hb.trans hδ1) j
      have hA' := localCoeff_abs_le (eta_isSign p) (hb'.trans hδ1) j
      have hL := localCoeff_lip (eta_isSign p) (hb.trans hδ1) (hb'.trans hδ1) j
      have hC := choose3_le_choose7 j
      have hC0 : (0 : ℝ) ≤ ((j + 7).choose 7 : ℝ) := by positivity
      have hdiv : |localCoeff (eta p) (cTot Y c p) j - localCoeff (eta p) (cTot Y c' p) j| / ε ≤
          2 * ((j + 7).choose 7 : ℝ) := by
        rw [div_le_iff₀ hε0]
        calc _ ≤ 2 * ((j + 7).choose 7 : ℝ) * |cTot Y c p - cTot Y c' p| := hL
          _ ≤ 2 * ((j + 7).choose 7 : ℝ) * ε := mul_le_mul_of_nonneg_left hd' (by positivity)
      have := max_le hA hA'
      linarith
  · obtain ⟨h0, h0'⟩ := hs.loc_notQ hQ
    simp only [gD, gloc, hQ, if_false, hj0, h0, h0', sub_self, abs_zero, zero_div, add_zero,
      max_self]
    exact fprs_lc0_abs_le p j

/-- (7.13): `|w_n| ≤ ε g(n)`. -/
lemma w_le_g (hε : ε = epsD c c') (hε0 : 0 < ε) (n : ℕ) :
    |wD Y c c' n| ≤ ε * mf (gD Y δ ε c c') n := by
  have hloc := (hs.gD_locMaj hε hε0)
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [hs.w_zero]; simp
  by_cases hp : n.Prime
  · rw [hs.w_prime hp, abs_zero]; exact mul_nonneg hε0.le (mf_nonneg hloc.nonneg n)
  rw [hs.w_nonprime hp, euler_eq_prod _ hn0, euler_eq_prod _ hn0, mf_eq_prod' _ hn0]
  set u := fun p => localCoeff (eta p) (cTot Y c p) (n.factorization p)
  set v := fun p => localCoeff (eta p) (cTot Y c' p) (n.factorization p)
  refine (prod_sub_le_A n.primeFactors u v (fun p => max |u p| |v p|)
    (fun p => |u p - v p| / ε) hε0.le (fun p _ => le_max_left _ _) (fun p _ => le_max_right _ _)
    (fun p _ => by rw [mul_div_cancel₀ _ hε0.ne']) (fun p _ => by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_)
    hε0.le
  have hj : 1 ≤ n.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    hn0 (Nat.dvd_of_mem_primeFactors hp)
  exact hs.local_A hε hε0 _ hj

/-- The three cases of (7.17) and Lemma 8.2. -/
lemma w_le_three (hε : ε = epsD c c') (hε0 : 0 < ε) {n : ℕ} (hn0 : n ≠ 0) :
    |wD Y c c' n| ≤ T1 Y (fun n => c n - c' n) n + 2 * δ * ε * mf (gD Y δ ε c c') n +
      ε * mf (gD Y δ ε c c') n * cubeInd (Pr Y) n := by
  have hloc := hs.gD_locMaj hε hε0
  have hT := T1_nonneg Y (fun n => c n - c' n) n
  have hg0 := mf_nonneg hloc.nonneg n
  have hcube0 := cubeInd_nonneg (Pr Y) n
  have hδ := hs.hδ
  have hR0 : 0 ≤ 2 * δ * ε * mf (gD Y δ ε c c') n := by positivity
  have hR1 : 0 ≤ ε * mf (gD Y δ ε c c') n * cubeInd (Pr Y) n := by positivity
  by_cases hp : n.Prime
  · rw [hs.w_prime hp, abs_zero]; linarith
  set S := n.primeFactors
  set u := fun p => localCoeff (eta p) (cTot Y c p) (n.factorization p)
  set v := fun p => localCoeff (eta p) (cTot Y c' p) (n.factorization p)
  have hw : wD Y c c' n = ∏ p ∈ S, u p - ∏ p ∈ S, v p := by
    rw [hs.w_nonprime hp, euler_eq_prod _ hn0, euler_eq_prod _ hn0]
  have hj : ∀ p ∈ S, 1 ≤ n.factorization p := fun p hp' =>
    (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp')
  -- Case A: a non-`𝒬` prime with exponent not divisible by 4: `a = a' = 0`.
  by_cases hA : ∃ p ∈ S, ¬ inQ Y p ∧ ¬ 4 ∣ n.factorization p
  · obtain ⟨p, hpS, hQ, h4⟩ := hA
    have hu : u p = 0 := by
      simp only [u, (hs.loc_notQ hQ).1]; exact fprs_lc0_eq_zero p h4
    have hv : v p = 0 := by
      simp only [v, (hs.loc_notQ hQ).2]; exact fprs_lc0_eq_zero p h4
    rw [hw, prod_eq_zero hpS hu, prod_eq_zero hpS hv, sub_zero, abs_zero]; linarith
  push_neg at hA
  -- Case B: a cube of a prime of `𝒬`.
  by_cases hB : ∃ q ∈ S, inQ Y q ∧ 3 ≤ n.factorization q
  · obtain ⟨q, hqS, hQ, h3⟩ := hB
    have hP : Pr Y < q := hloc.big q hQ (Nat.prime_of_mem_primeFactors hqS)
    have hc1 : cubeInd (Pr Y) n = 1 := by
      unfold cubeInd; rw [if_pos ⟨q, hqS, hP, h3⟩]
    have := hs.w_le_g hε hε0 n
    rw [hc1, mul_one]; linarith
  push_neg at hB
  -- Case 1: all local parameters agree.
  by_cases h1 : ∀ p ∈ S, cTot Y c p = cTot Y c' p
  · have : ∏ p ∈ S, u p = ∏ p ∈ S, v p := prod_congr rfl fun p hp' => by
      simp only [u, v, h1 p hp']
    rw [hw, this, sub_self, abs_zero]; linarith
  push_neg at h1
  obtain ⟨q, hqS, hqne⟩ := h1
  have hYq : Y < q := by
    by_contra h; exact hqne (hs.loc_eq_of_le (not_lt.1 h))
  have hQq : inQ Y q := Or.inr hYq
  set e : ℕ → ℕ := fun p => if inQ Y p then n.factorization p else 0
  have heq : e q = n.factorization q := by simp [e, hQq]
  have hl : e q + ∑ p ∈ S.erase q, e p = ∑ p ∈ S, e p := add_sum_erase _ _ hqS
  have hjq := hj q hqS
  rcases Nat.lt_or_ge (∑ p ∈ S, e p) 2 with hl1 | hl2
  · -- Case `r = q`: `n = k⁴ q`.
    have hrest : ∑ p ∈ S.erase q, e p = 0 := by omega
    have hvq : n.factorization q = 1 := by omega
    have hnQ : ∀ p ∈ S.erase q, ¬ inQ Y p := by
      intro p hp' hQ
      have : e p = 0 := (sum_eq_zero_iff.1 hrest) p hp'
      simp only [e, hQ, if_true] at this
      have := hj p (mem_of_mem_erase hp'); omega
    have h4 : ∀ p ∈ S.erase q, 4 ∣ n.factorization p :=
      fun p hp' => hA p (mem_of_mem_erase hp') (hnQ p hp')
    -- Lemma 13.2: away from `q` both products are the same `λ(k)`, `|λ(k)| ≤ 1`
    -- (in d4, `= 1`).
    have hsame : ∀ p ∈ S.erase q, v p = u p := by
      intro p hp'
      simp only [u, v, (hs.loc_notQ (hnQ p hp')).1, (hs.loc_notQ (hnQ p hp')).2]
    have hlam : |∏ p ∈ S.erase q, u p| ≤ 1 := by
      rw [abs_prod]
      refine prod_le_one₀ (fun p _ => abs_nonneg _) fun p hp' => ?_
      simp only [u, (hs.loc_notQ (hnQ p hp')).1]
      exact fprs_lc0_abs_le_one p _
    have hU : ∏ p ∈ S, u p = c q * ∏ p ∈ S.erase q, u p := by
      rw [← mul_prod_erase _ _ hqS]
      congr 1
      simp only [u, hvq, localCoeff_one, (hs.loc_gt hYq).1]
    have hP : ∏ p ∈ S.erase q, v p = ∏ p ∈ S.erase q, u p := prod_congr rfl hsame
    have hV : ∏ p ∈ S, v p = c' q * ∏ p ∈ S.erase q, u p := by
      rw [← mul_prod_erase _ _ hqS, hP]
      congr 1
      simp only [v, hvq, localCoeff_one, (hs.loc_gt hYq).2]
    obtain ⟨k, hk, hk0⟩ := exists_fourth hn0 hqS hvq h4
    have hk2 : 2 ≤ k := by
      by_contra h
      have : k = 1 := by omega
      rw [this, one_pow, one_mul] at hk
      exact hp (hk ▸ Nat.prime_of_mem_primeFactors hqS)
    have := T1_ge Y (fun n => c n - c' n) hk hk2 (Nat.prime_of_mem_primeFactors hqS) hYq
    have hm : |c q - c' q| * |∏ p ∈ S.erase q, u p| ≤ |c q - c' q| :=
      mul_le_of_le_one_right (abs_nonneg _) hlam
    rw [hw, hU, hV, ← sub_mul, abs_mul]; linarith
  · -- Case `r` cube-free composite: (7.14).
    set b : ℕ → ℝ := fun p => if inQ Y p then g1 Y δ ε c c' p ^ n.factorization p else 1
    have hg1 := hs.g1_nonneg hε0
    have hδ0 := hδ.le
    have hB' := prod_sub_le_B S u v b e hδ0 hε0.le
      (fun p hp' => by
        by_cases hQ : inQ Y p
        · obtain ⟨ha, -, -, -⟩ := hs.loc_Q hε hε0 hQ
          have hv2 := hB p hp' hQ
          simp only [u, e, b, hQ, if_true]
          rcases (show n.factorization p = 1 ∨ n.factorization p = 2 by
            have := hj p hp'; omega) with h | h
          · rw [h, localCoeff_one]; simpa using ha
          · rw [h, localCoeff_two, abs_pow]
            have := pow_le_pow_left₀ (abs_nonneg _) ha 2
            nlinarith [this]
        · simp only [u, e, b, hQ, if_false, pow_zero, mul_one, (hs.loc_notQ hQ).1]
          exact fprs_lc0_abs_le_one p _)
      (fun p hp' => by
        by_cases hQ : inQ Y p
        · obtain ⟨-, ha', -, -⟩ := hs.loc_Q hε hε0 hQ
          simp only [v, e, b, hQ, if_true]
          rcases (show n.factorization p = 1 ∨ n.factorization p = 2 by
            have := hj p hp'; have := hB p hp' hQ; omega) with h | h
          · rw [h, localCoeff_one]; simpa using ha'
          · rw [h, localCoeff_two, abs_pow]
            have := pow_le_pow_left₀ (abs_nonneg _) ha' 2
            nlinarith [this]
        · simp only [v, e, b, hQ, if_false, pow_zero, mul_one, (hs.loc_notQ hQ).2]
          exact fprs_lc0_abs_le_one p _)
      (fun p hp' => by
        by_cases hQ : inQ Y p
        · obtain ⟨ha, ha', hd, -⟩ := hs.loc_Q hε hε0 hQ
          simp only [u, v, e, b, hQ, if_true]
          rcases (show n.factorization p = 1 ∨ n.factorization p = 2 by
            have := hj p hp'; have := hB p hp' hQ; omega) with h | h
          · rw [h, localCoeff_one, localCoeff_one]
            push_cast
            have := mul_le_mul_of_nonneg_left hd hδ0
            nlinarith
          · rw [h, localCoeff_two, localCoeff_two]
            push_cast
            have hsq : |cTot Y c p ^ 2 - cTot Y c' p ^ 2| =
                |cTot Y c p - cTot Y c' p| * |cTot Y c p + cTot Y c' p| := by
              rw [← abs_mul]; congr 1; ring
            have hsum : |cTot Y c p + cTot Y c' p| ≤ 2 * (δ * g1 Y δ ε c c' p) :=
              (abs_add_le _ _).trans (by linarith)
            rw [hsq]
            have h1' := mul_le_mul hd hsum (abs_nonneg _) (by have := hg1 p; positivity)
            have := mul_le_mul_of_nonneg_left h1' hδ0
            nlinarith
        · simp [u, v, e, b, hQ, (hs.loc_notQ hQ).1, (hs.loc_notQ hQ).2])
    have hbg : ∏ p ∈ S, b p ≤ mf (gD Y δ ε c c') n := by
      rw [mf_eq_prod' _ hn0]
      refine prod_le_prod₀ (fun p _ => by simp only [b]; split_ifs <;> first | exact pow_nonneg (hg1 p) _ | norm_num)
        fun p hp' => ?_
      have hj0 : n.factorization p ≠ 0 := by have := hj p hp'; omega
      by_cases hQ : inQ Y p
      · simp only [b, gD, gloc, hQ, if_true, hj0, if_false]
        rcases (show n.factorization p = 1 ∨ n.factorization p = 2 by
            have := hj p hp'; have := hB p hp' hQ; omega) with h | h
        · simp [h]
        · rw [h]; simp only [OfNat.ofNat_ne_one, if_false]
          have := hs.g1_le_two hε hε0 p
          have : g1 Y δ ε c c' p ^ 2 ≤ 4 := by nlinarith [hg1 p]
          norm_num [Nat.choose]; linarith
      · simp only [b, gD, gloc, hQ, if_false, hj0, if_pos (hA p hp' hQ), le_refl]
    have hlδ := ldelta_le _ hl2 hδ0 hs.hδ4
    have hB0 : 0 ≤ ∏ p ∈ S, b p := prod_nonneg fun p _ => by simp only [b]; split_ifs <;> first | exact pow_nonneg (hg1 p) _ | norm_num
    rw [hw]
    have key : δ * |∏ p ∈ S, u p - ∏ p ∈ S, v p| ≤ δ * (2 * δ * ε * mf (gD Y δ ε c c') n) := by
      calc δ * |∏ p ∈ S, u p - ∏ p ∈ S, v p|
          ≤ ε * ((∑ p ∈ S, e p : ℕ) : ℝ) * δ ^ (∑ p ∈ S, e p) * ∏ p ∈ S, b p := hB'
        _ = ε * (((∑ p ∈ S, e p : ℕ) : ℝ) * δ ^ (∑ p ∈ S, e p)) * ∏ p ∈ S, b p := by ring
        _ ≤ ε * (2 * δ ^ 2) * mf (gD Y δ ε c c') n := by
            gcongr
        _ = δ * (2 * δ * ε * mf (gD Y δ ε c c') n) := by ring
    have := le_of_mul_le_mul_left key hδ
    linarith

end Setup

end ChangeAux
end SF
