module

public import SelbergOrthogonality.Definitions
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

/-! # The Ramanujan estimate for Dirichlet convolution -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem prime_power_divisors {r : ℝ} (hr : 1 < r) (k : ℕ) :
    (↑(k+1:ℕ):ℝ) ≤ r/(r-1) * r^k := by
  calc
    _ = ∑ _i ∈ range (k+1), (1:ℝ) := by simp
    _ ≤ ∑ i ∈ range (k+1), r^i := sum_le_sum fun _ _ => one_le_pow₀ hr.le
    _ ≤ _ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < r-1),geom_sum_mul,pow_succ']
      exact sub_le_self _ zero_le_one

theorem divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card:ℝ) ≤ C * (n:ℝ)^ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2)
  let r : ℝ := 2^ε
  have hr : 1 < r := one_lt_rpow one_lt_two hε
  let c (p : ℕ) := if p < N then max 1 (r/(r-1)) else 1
  have hc (p : ℕ) : 1 ≤ c p := by unfold c; split <;> simp
  have hc' (p : ℕ) : 0 < c p := zero_lt_one.trans_le (hc _)
  have hpk (p : ℕ) (hp : p.Prime) (k : ℕ) : (↑(k+1:ℕ):ℝ) ≤ c p * ((p^k:ℕ):ℝ)^ε := by
    rw [Nat.cast_pow,← rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (k:ℝ),rpow_mul_natCast
      (Nat.cast_nonneg p)]
    by_cases ht : p < N
    · apply (prime_power_divisors hr k).trans
      have hb : r ≤ (p:ℝ)^ε :=
        rpow_le_rpow zero_le_two (by exact_mod_cast hp.two_le) hε.le
      exact mul_le_mul (by simp [c,ht])
        (pow_le_pow_left₀ (zero_le_one.trans hr.le) hb k) (by positivity) (hc' _).le
    have hb : (2:ℝ) ≤ (p:ℝ)^ε := hN p (le_of_not_gt ht)
    rw [show c p = 1 by simp [c,ht],one_mul]
    apply le_trans _ (pow_le_pow_left₀ zero_le_two hb k)
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [one_le_pow₀ (n := k) (by norm_num : (1:ℝ) ≤ 2)]
  refine ⟨∏ p ∈ range N, c p,prod_pos (fun _ _ => hc' _),fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn,zero_rpow hε.ne']
  rw [Nat.card_divisors hn,Nat.cast_prod]
  apply (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun p hp => hpk _ (Nat.prime_of_mem_primeFactors hp) (n.factorization p))).trans
  rw [prod_mul_distrib,finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _),
    ← Nat.cast_prod,← Nat.prod_primeFactors_pow_factorization hn]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ = ∏ p ∈ n.primeFactors ∩ range N, c p := by
      symm
      refine prod_subset inter_subset_left ?_
      intro p hp hp'
      have ht : ¬p < N := fun h => hp' (mem_inter.mpr ⟨hp,mem_range.mpr h⟩)
      simp [c,ht]
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ inter_subset_right
      (fun _ _ => (hc' _).le) (fun _ _ _ => hc _)

theorem Ramanujan.mul {a b : Coeff} (ha : Ramanujan a) (hb : Ramanujan b) :
    Ramanujan (a*b) := by
  intro ε hε
  obtain ⟨A,h₁⟩ := ha _ (half_pos hε)
  obtain ⟨B,h₂⟩ := hb _ (half_pos hε)
  obtain ⟨C,hC,h₃⟩ := divisor_bound (half_pos hε)
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (h₁ 1)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (h₂ 1)
  refine ⟨C*(A*B),fun n => ?_⟩
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => a x * b y)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ n.divisors, A*B*(n:ℝ)^(ε/2) := by
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul]
      apply (mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) (by positivity)).trans
      rw [mul_mul_mul_comm,← mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        ← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (h₃ n) (by positivity : 0 ≤ A*B*(n:ℝ)^(ε/2))).trans
      rw [mul_mul_mul_comm C,← rpow_add_of_nonneg (Nat.cast_nonneg _) (half_pos hε).le
        (half_pos hε).le,add_halves]

end Selberg
