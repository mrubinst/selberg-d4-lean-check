module

public import SelbergOrthogonality.Definitions
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Linear local factors and the squarefree extension -/

noncomputable section

open Filter Finset Real
namespace Selberg

section Extension

variable {R : Type*} [CommMonoidWithZero R]

/-- Extend values at the primes by multiplication on squarefree numbers. -/
def extend (v : ℕ → R) : ArithmeticFunction R where
  toFun n := if Squarefree n then ∏ p ∈ n.primeFactors, v p else 0
  map_zero' := by simp

theorem extend_eq (v : ℕ → R) {n : ℕ} (h : Squarefree n) :
    extend v n = ∏ p ∈ n.primeFactors, v p := by
  simp [extend, h]

theorem extend_zero (v : ℕ → R) {n : ℕ} (h : ¬Squarefree n) : extend v n = 0 := by
  simp [extend, h]

@[simp] theorem extend_one (v : ℕ → R) : extend v 1 = 1 := by
  simp [extend_eq v squarefree_one]

theorem extend_prime (v : ℕ → R) {p : ℕ} (h : p.Prime) : extend v p = v p := by
  rw [extend_eq v h.prime.squarefree, h.primeFactors, Finset.prod_singleton]

theorem extend_prime_power (v : ℕ → R) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) :
    extend v (p ^ k) = 0 := by
  apply extend_zero
  intro hs
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  rw [← sq]
  exact pow_dvd_pow _ hk

theorem extend_mult (v : ℕ → R) : (extend v).IsMultiplicative := by
  refine ⟨extend_one v, fun {m n} hc => ?_⟩
  by_cases hm : Squarefree m
  · by_cases hn : Squarefree n
    · rw [extend_eq v ((Nat.squarefree_mul hc).mpr ⟨hm, hn⟩), extend_eq v hm, extend_eq v hn,
        Nat.primeFactors_mul hm.ne_zero hn.ne_zero, prod_union hc.disjoint_primeFactors]
    · rw [extend_zero v hn, mul_zero]
      exact extend_zero v (fun h => hn ((Nat.squarefree_mul hc).mp h).2)
  · rw [extend_zero v hm, zero_mul]
    exact extend_zero v (fun h => hm ((Nat.squarefree_mul hc).mp h).1)

end Extension

theorem extend_nonneg {v : ℕ → ℝ} (hv : ∀ p, 0 ≤ v p) (n : ℕ) : 0 ≤ extend v n := by
  by_cases h : Squarefree n
  · rw [extend_eq v h]
    exact prod_nonneg (fun p _ => hv p)
  · rw [extend_zero v h]

theorem extend_mono {v w : ℕ → ℝ} (hv : ∀ p, 0 ≤ v p)
    (h : ∀ p : ℕ, p.Prime → v p ≤ w p) (n : ℕ) : extend v n ≤ extend w n := by
  by_cases hn : Squarefree n
  · rw [extend_eq v hn, extend_eq w hn]
    exact prod_le_prod₀ (fun p _ => hv p) (fun p hp => h p (Nat.prime_of_mem_primeFactors hp))
  · rw [extend_zero v hn, extend_zero w hn]

theorem norm_extend {K : Type*} [NormedField K] (v : ℕ → K) (n : ℕ) :
    ‖extend v n‖ = extend (fun p => ‖v p‖) n := by
  by_cases hn : Squarefree n
  · rw [extend_eq _ hn, extend_eq _ hn, norm_prod]
  · rw [extend_zero _ hn, extend_zero _ hn, norm_zero]

theorem extend_div (v : ℕ → ℝ) (n : ℕ) :
    extend v n / (n : ℝ) = extend (fun p => v p / (p : ℝ)) n := by
  by_cases h : Squarefree n
  · rw [extend_eq _ h, extend_eq _ h, prod_div_distrib, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree h]
  · rw [extend_zero _ h, extend_zero _ h, zero_div]

/-- The absolute squarefree sum over any finite set is bounded by
the product over all primes occurring in that set. -/
theorem extend_sum_le {v : ℕ → ℝ} (hv : ∀ p, 0 ≤ v p)
    (hs : Summable v) (s : Finset ℕ) :
    ∑ n ∈ s, extend v n ≤ exp (∑' p, v p) := by
  let t := s.biUnion Nat.primeFactors
  classical
  calc
    _ = ∑ n ∈ s.filter Squarefree, extend v n :=
      (sum_subset (filter_subset _ _) fun n hn hn' =>
        extend_zero v (fun h => hn' (mem_filter.mpr ⟨hn, h⟩))).symm
    _ ≤ ∑ r ∈ t.powerset, ∏ p ∈ r, v p := by
      refine sum_le_sum_of_injOn Nat.primeFactors ?_ ?_ ?_
        (fun _ _ _ => prod_nonneg fun p _ => hv p)
      · intro a ha b hb hab
        have h1 := (mem_filter.mp ha).2
        have h2 := (mem_filter.mp hb).2
        exact (Nat.prod_primeFactors_of_squarefree h1).symm.trans
          ((congrArg (fun r : Finset ℕ => ∏ p ∈ r, p) hab).trans
            (Nat.prod_primeFactors_of_squarefree h2))
      · intro r hr
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
        exact mem_powerset.mpr fun _ hp => mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, hp⟩
      · exact fun _ hn => (extend_eq v (mem_filter.mp hn).2).le
    _ = ∏ p ∈ t, (1 + v p) := (prod_one_add _).symm
    _ ≤ ∏ p ∈ t, exp (v p) := by
      refine prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (hv p)) fun p _ => ?_
      rw [add_comm]
      exact add_one_le_exp _
    _ ≤ _ := by
      rw [← exp_sum, exp_le_exp]
      exact hs.sum_le_tsum t fun p _ => hv p

theorem extend_summable {v : ℕ → ℝ} (hv : ∀ p, 0 ≤ v p) (hs : Summable v) :
    Summable (fun n => extend v n) :=
  summable_of_sum_le (extend_nonneg hv) (extend_sum_le hv hs)

theorem extend_div_summable {v : ℕ → ℝ} (hv : ∀ p, 0 ≤ v p)
    (hs : Summable fun p => v p / p) : Summable (fun n => extend v n / n) := by
  simp_rw [extend_div]
  exact extend_summable (fun p => div_nonneg (hv p) (by positivity)) hs

theorem extend_div_bound {v : ℕ → ℝ} (hv : ∀ p, 0 ≤ v p)
    (hs : Summable fun p => v p / p) :
    ∑' n, extend v n / n ≤ exp (∑' p, v p / p) := by
  simp_rw [extend_div]
  have hp : ∀ p, 0 ≤ v p / p := fun p => div_nonneg (hv p) (by positivity)
  exact Real.tsum_le_of_sum_le (extend_nonneg hp) (extend_sum_le hp hs)

/-- A finite initial set of primes costs just a constant for a squarefree product. -/
theorem ramanujan_extend {v : ℕ → ℂ}
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop, p.Prime → ‖v p‖ ≤ (p : ℝ) ^ ε) :
    Ramanujan (extend v) := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv ε hε)
  let c (p : ℕ) := if p < N then max 1 ‖v p‖ else 1
  have hc (p : ℕ) : 1 ≤ c p := by unfold c; split <;> simp
  have hc' (p : ℕ) : 0 ≤ c p := zero_le_one.trans (hc p)
  refine ⟨∏ p ∈ range N, c p, fun n => ?_⟩
  by_cases hn : Squarefree n
  · rw [extend_eq _ hn, norm_prod]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (c p * (p : ℝ)^ε) := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro p hp
        have h := Nat.prime_of_mem_primeFactors hp
        by_cases h' : p < N
        · refine le_trans (show ‖v p‖ ≤ c p by simp [c, h']) ?_
          exact le_mul_of_one_le_right (hc' _) (one_le_rpow
            (by exact_mod_cast h.one_lt.le) hε.le)
        · exact (hN p (le_of_not_gt h') h).trans (le_mul_of_one_le_left
            (by positivity) (hc _))
      _ ≤ _ := by
        rw [prod_mul_distrib, finsetProd_rpow _ _ (fun _ _ => by positivity),
          ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          _ = ∏ p ∈ n.primeFactors ∩ range N, c p := by
            symm
            refine prod_subset inter_subset_left ?_
            intro p hp hp'
            have h : ¬p < N := fun h => hp' (mem_inter.mpr ⟨hp, mem_range.mpr h⟩)
            simp [c, h]
          _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ inter_subset_right
            (fun _ _ => hc' _) (fun _ _ _ => hc _)
  · rw [extend_zero _ hn, norm_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => hc' _) (by positivity)

theorem euler_extend {v : ℕ → ℂ} {θ : ℝ} (hθ : θ < 1 / 2)
    (hv : ∀ p : ℕ, p.Prime → ‖v p‖ ≤ (p : ℝ)^θ) : Euler (extend v) := by
  refine ⟨θ, 1, hθ, zero_lt_one, fun p hp => ?_⟩
  let b (j : ℕ) := (-1 : ℂ)^(j+1) * (v p)^j / j
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  refine ⟨b, by simp [b, extend_prime v hp], ?_, ?_⟩
  · intro j hj
    simp only [b, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
    rw [mul_comm (j : ℝ), rpow_mul_natCast (by positivity)]
    exact (div_le_self (by positivity) (by exact_mod_cast hj)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hv _ hp) _)
  · intro z hz
    have hle : ‖v p‖ ≤ p := (hv p hp).trans
      (rpow_le_self_of_one_le hp'.le (by linarith))
    have hlt : ‖v p * z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg z)).trans_lt
        ((mul_lt_mul_of_pos_left hz (by positivity)).trans_eq
          (mul_inv_cancel₀ (by positivity : (p : ℝ) ≠ 0)))
    have hn : 1 + v p * z ≠ 0 := by
      intro h
      rw [add_comm, add_eq_zero_iff_eq_neg] at h
      simp [h] at hlt
    refine ⟨Complex.log (1 + v p * z), ?_, ?_⟩
    · have h := Complex.hasSum_taylorSeries_log hlt
      have h' := (hasSum_nat_add_iff (f := fun j : ℕ =>
        (-1 : ℂ)^(j+1) * (v p * z)^j / j) (g := Complex.log (1 + v p * z)) 1).mpr
        (by simpa using h)
      convert h' using 1
      ext j
      unfold b
      rw [mul_pow]
      ring
    · rw [Complex.exp_log hn]
      let F (j : ℕ) := extend v (p ^ j) * z ^ j
      have hf : HasSum (fun j => F (j+2)) 0 := by
        have he (j : ℕ) : F (j + 2) = 0 := by simp [F, extend_prime_power v hp (Nat.le_add_left 2 j)]
        simp_rw [he]
        exact hasSum_zero
      simpa [F, sum_range_succ, extend_prime v hp] using (hasSum_nat_add_iff 2).mp hf

end Selberg
