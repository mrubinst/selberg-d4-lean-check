import SelbergFPRS.Euler.Local

/-!
# Multiplicative bookkeeping for Lemma 7.2

Instead of building a Banach algebra we bound finite partial sums `∑_{n < M} |a(n)| n^{-κ}`
directly: for `n < M` the coefficient `a(n)` is a product over the primes `p < M` of local
coefficients, so the partial sum is at most the product of the local sums
`∑_k |A_k(c_p)| p^{-kκ} ≤ (1 - b_p)^{-1}`, with `b_p = |c_p| x + |c_p| x^3 + x^4`, `x = p^{-κ}`
(majorant of the recursion of `1/Q_{t,e}`, using `|e| ≤ 1`), and `∏ (1 - b_p)^{-1} ≤ (1 - ∑ b_p)^{-1}`.

Adapted from `../lean/SelbergD10/Euler/Local.lean` and `../lean/SelbergD10/Euler/Mult.lean`.
-/

noncomputable section
open Real Finset

namespace SF
namespace EulerAux

/-! ### The Euler product coefficients -/

lemma ec_zero (c : ℕ → ℝ) : eulerCoeff c 0 = 0 := by simp [eulerCoeff]

lemma ec_one (c : ℕ → ℝ) : eulerCoeff c 1 = 1 := by simp [eulerCoeff]

lemma ec_prime_pow (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    eulerCoeff c (p ^ k) = localCoeff (eta p) (c p) k := by
  rw [eulerCoeff, ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (h := fun q j => localCoeff (eta q) (c q) j) (lc_zero _ (c p))]

lemma ec_prime (c : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : eulerCoeff c p = c p := by
  rw [← pow_one p, ec_prime_pow c hp, lc_one, pow_one]

lemma ec_mul (c : ℕ → ℝ) {m n : ℕ} (h : m.Coprime n) :
    eulerCoeff c (m * n) = eulerCoeff c m * eulerCoeff c n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at h
    subst h
    simp [ec_zero, ec_one]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Nat.coprime_zero_right] at h
    subst h
    simp [ec_zero, ec_one]
  rw [eulerCoeff, eulerCoeff, eulerCoeff, ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm,
    ite_eq_right hn, Nat.factorization_mul hm hn, Finsupp.prod_add_index_of_disjoint]
  rw [Nat.support_factorization, Nat.support_factorization]
  exact h.disjoint_primeFactors

/-- `|a(n)| ≤ d(n)^4` when all `|c_p| ≤ 1`. -/
lemma ec_abs_le (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (n : ℕ) :
    |eulerCoeff c n| ≤ (n.divisors.card : ℝ) ^ 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [eulerCoeff]
  rw [eulerCoeff, ite_eq_right hn, Finsupp.prod, Nat.support_factorization, Finset.abs_prod,
    Nat.card_divisors hn, Nat.cast_prod, ← Finset.prod_pow]
  apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro p _
  have h := lc_abs_le_pow (eta_sign p) (hc p) (n.factorization p)
  push_cast
  exact h

/-! ### The recursion majorant -/

lemma shift_sum (f : ℕ → ℝ) (d m : ℕ) :
    ∑ j ∈ range m, (if d ≤ j then f (j - d) else 0) = ∑ i ∈ range (m - d), f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases h : d ≤ m
    · rw [if_pos h, show m + 1 - d = (m - d) + 1 by omega, sum_range_succ]
    · rw [if_neg h, show m + 1 - d = 0 by omega, show m - d = 0 by omega]; simp

lemma shift_sum_le (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (d m : ℕ) :
    ∑ j ∈ range m, (if d ≤ j then f (j - d) else 0) ≤ ∑ i ∈ range m, f i := by
  rw [shift_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.sub_le m d))
    (fun i _ _ => hf i)

/-- Partial sums of a sequence obeying the majorised recursion of `1 / Q_{t,e}`. -/
lemma rec_sum_bound (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) {α x : ℝ} (hα : 0 ≤ α) (hx : 0 ≤ x)
    (hrec : ∀ k, f (k + 1) ≤ α * f k + (if 2 ≤ k then α * f (k - 2) else 0)
        + (if 3 ≤ k then f (k - 3) else 0))
    (m : ℕ) :
    ∑ k ∈ range (m + 1), f k * x ^ k ≤
      f 0 + (α * x + α * x ^ 3 + x ^ 4) * ∑ k ∈ range m, f k * x ^ k := by
  have hF0 : ∀ k, 0 ≤ f k * x ^ k := fun k => mul_nonneg (hf k) (pow_nonneg hx k)
  have hpt : ∀ k, f (k + 1) * x ^ (k + 1) ≤ α * x * (f k * x ^ k)
      + α * x ^ 3 * (if 2 ≤ k then f (k - 2) * x ^ (k - 2) else 0)
      + x ^ 4 * (if 3 ≤ k then f (k - 3) * x ^ (k - 3) else 0) := by
    intro k
    refine (mul_le_mul_of_nonneg_right (hrec k) (pow_nonneg hx (k + 1))).trans (le_of_eq ?_)
    by_cases h2 : 2 ≤ k
    · have e2 : x ^ (k + 1) = x ^ 3 * x ^ (k - 2) := by rw [← pow_add]; congr 1; omega
      by_cases h3 : 3 ≤ k
      · have e3 : x ^ (k + 1) = x ^ 4 * x ^ (k - 3) := by rw [← pow_add]; congr 1; omega
        simp only [if_pos h2, if_pos h3]
        linear_combination (α * f (k - 2)) * e2 + f (k - 3) * e3
      · simp only [if_pos h2, if_neg h3]
        linear_combination (α * f (k - 2)) * e2
    · have h3 : ¬ 3 ≤ k := by omega
      simp only [if_neg h2, if_neg h3]
      ring
  rw [sum_range_succ', pow_zero, mul_one]
  have hsum := sum_le_sum (s := range m) (fun k _ => hpt k)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have s2 : ∑ j ∈ range m, (if 2 ≤ j then f (j - 2) * x ^ (j - 2) else 0) ≤
      ∑ i ∈ range m, f i * x ^ i := shift_sum_le (fun i => f i * x ^ i) hF0 2 m
  have s3 : ∑ j ∈ range m, (if 3 ≤ j then f (j - 3) * x ^ (j - 3) else 0) ≤
      ∑ i ∈ range m, f i * x ^ i := shift_sum_le (fun i => f i * x ^ i) hF0 3 m
  have := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ α * x ^ 3)
  have := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ x ^ 4)
  nlinarith

lemma abs_add_sub_le (a b c : ℝ) : |a + b - c| ≤ |a| + |b| + |c| := by
  have := abs_add_three a b (-c)
  rwa [abs_neg, ← sub_eq_add_neg] at this

/-- (13.1) majorised, for `|e| ≤ 1`. -/
lemma loc_rec {e : ℝ} (he : |e| ≤ 1) (t : ℝ) (k : ℕ) :
    |localCoeff e t (k + 1)| ≤ |t| * |localCoeff e t k|
      + (if 2 ≤ k then |t| * |localCoeff e t (k - 2)| else 0)
      + (if 3 ≤ k then |localCoeff e t (k - 3)| else 0) := by
  have hm : ∀ y : ℝ, 0 ≤ y → |e| * y ≤ y := fun y hy => mul_le_of_le_one_left hy he
  have h2 := hm (|t| * |localCoeff e t (k - 2)|) (by positivity)
  have h3 := hm |localCoeff e t (k - 3)| (abs_nonneg _)
  rw [lc_succ]
  refine (abs_add_sub_le _ _ _).trans ?_
  split_ifs <;> simp only [abs_mul, abs_zero, add_zero] <;> nlinarith

/-- The value at `x` of the majorant `|t| X + |t| X^3 + X^4` of `tX + etX^3 - eX^4`
(`|e| ≤ 1`). -/
def bloc (t x : ℝ) : ℝ := |t| * x + |t| * x ^ 3 + x ^ 4

lemma bloc_nonneg (t : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ bloc t x := by
  unfold bloc; positivity

lemma sum_mono (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (m : ℕ) :
    ∑ k ∈ range m, f k ≤ ∑ k ∈ range (m + 1), f k := by
  rw [sum_range_succ]; linarith [hf m]

/-- `∑_k |A_k(t)| x^k ≤ 1 / (1 - b)`. -/
lemma loc_sum_le {e : ℝ} (he : |e| ≤ 1) (t x : ℝ) (hx : 0 ≤ x) (hb : bloc t x < 1) (K : ℕ) :
    ∑ k ∈ range K, |localCoeff e t k| * x ^ k ≤ 1 / (1 - bloc t x) := by
  have hb0 := bloc_nonneg t hx
  have hpos : 0 < 1 - bloc t x := by linarith
  rcases K with _ | m
  · simp only [range_zero, sum_empty]; positivity
  have h := rec_sum_bound (fun k => |localCoeff e t k|) (fun k => abs_nonneg _)
    (abs_nonneg t) hx (fun k => loc_rec he t k) m
  simp only [lc_zero, abs_one] at h
  have hmono := sum_mono (fun k => |localCoeff e t k| * x ^ k)
    (fun k => mul_nonneg (abs_nonneg _) (pow_nonneg hx k)) m
  rw [le_div_iff₀ hpos]
  have hb : bloc t x = |t| * x + |t| * x ^ 3 + x ^ 4 := rfl
  nlinarith [mul_le_mul_of_nonneg_left hmono hb0]

/-! ### The weights `x_p = p^{-κ}` -/

/-- `x_p = p^{-κ}`. -/
def xw (p : ℕ) : ℝ := (p : ℝ) ^ (-κ)

lemma xw_nonneg (p : ℕ) : 0 ≤ xw p := Real.rpow_nonneg (Nat.cast_nonneg p) _

lemma xw_pow (p k : ℕ) : xw p ^ k = (p : ℝ) ^ (-κ * k) := by
  unfold xw; rw [Real.rpow_mul_natCast (Nat.cast_nonneg p)]

/-! ### Products -/

lemma one_sub_sum_le_prod (P : Finset ℕ) (b : ℕ → ℝ) (hb0 : ∀ p ∈ P, 0 ≤ b p)
    (hb1 : ∀ p ∈ P, b p ≤ 1) : 1 - ∑ p ∈ P, b p ≤ ∏ p ∈ P, (1 - b p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [sum_insert has, prod_insert has]
    have ih' := ih (fun p hp => hb0 p (mem_insert_of_mem hp))
      (fun p hp => hb1 p (mem_insert_of_mem hp))
    have h0 := hb0 a (mem_insert_self a s)
    have h1 := hb1 a (mem_insert_self a s)
    have hs : 0 ≤ ∑ p ∈ s, b p := sum_nonneg (fun p hp => hb0 p (mem_insert_of_mem hp))
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 - b a)]

/-- `∏_p (1 - b_p)^{-1} ≤ (1 - ∑_p b_p)^{-1}`. -/
lemma prod_inv_le (P : Finset ℕ) (b : ℕ → ℝ) (hb0 : ∀ p ∈ P, 0 ≤ b p)
    (hb1 : ∀ p ∈ P, b p ≤ 1) (hsum : ∑ p ∈ P, b p < 1) :
    ∏ p ∈ P, (1 / (1 - b p)) ≤ 1 / (1 - ∑ p ∈ P, b p) := by
  rw [prod_div_distrib, prod_const_one]
  exact one_div_le_one_div_of_le (by linarith) (one_sub_sum_le_prod P b hb0 hb1)

/-! ### Coefficients as products over primes -/

lemma rpow_eq_prod (n : ℕ) (hn : n ≠ 0) (P : Finset ℕ) (hP : n.primeFactors ⊆ P) :
    (n : ℝ) ^ (-κ) = ∏ p ∈ P, xw p ^ (n.factorization p) := by
  have hsupp : n.factorization.support ⊆ P := by rwa [Nat.support_factorization]
  have h1 : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _)]
    push_cast; rfl
  rw [h1, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  refine prod_congr rfl (fun p _ => ?_)
  rw [xw_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

lemma euler_eq_prod (c : ℕ → ℝ) (n : ℕ) (hn : n ≠ 0) (P : Finset ℕ) (hP : n.primeFactors ⊆ P) :
    eulerCoeff c n = ∏ p ∈ P, localCoeff (eta p) (c p) (n.factorization p) := by
  have hsupp : n.factorization.support ⊆ P := by rwa [Nat.support_factorization]
  rw [eulerCoeff, if_neg hn,
    Finsupp.prod_of_support_subset _ hsupp _ (fun p _ => lc_zero _ _)]

/-- A partial sum of a product-type sequence is at most the product of the local sums. -/
lemma sum_le_prod_local (P : Finset ℕ) (G : ℕ → ℕ → ℝ) (hG : ∀ p k, 0 ≤ G p k)
    (F : Finset ℕ) (K : ℕ)
    (hF : ∀ n ∈ F, n ≠ 0 ∧ n.primeFactors ⊆ P ∧ ∀ p, n.factorization p < K) :
    ∑ n ∈ F, ∏ p ∈ P, G p (n.factorization p) ≤ ∏ p ∈ P, ∑ k ∈ range K, G p k := by
  classical
  have hR : ∏ p ∈ P, ∑ k ∈ range K, G p k =
      ∑ f ∈ Fintype.piFinset (fun _ : P => range K), ∏ p : P, G p (f p) := by
    rw [← prod_coe_sort P]
    exact prod_univ_sum (fun _ : P => range K) (fun p k => G p k)
  let φ : ℕ → (P → ℕ) := fun n p => n.factorization p
  have hinj : Set.InjOn φ F := by
    intro n hn m hm h
    obtain ⟨hn0, hnP, -⟩ := hF n hn
    obtain ⟨hm0, hmP, -⟩ := hF m hm
    apply Nat.factorization_inj hn0 hm0
    ext p
    by_cases hp : p ∈ P
    · exact congrFun h ⟨p, hp⟩
    · have h1 : p ∉ n.factorization.support := by
        rw [Nat.support_factorization]; exact fun h' => hp (hnP h')
      have h2 : p ∉ m.factorization.support := by
        rw [Nat.support_factorization]; exact fun h' => hp (hmP h')
      rw [Finsupp.notMem_support_iff.1 h1, Finsupp.notMem_support_iff.1 h2]
  have hL : ∑ n ∈ F, ∏ p ∈ P, G p (n.factorization p) =
      ∑ f ∈ F.image φ, ∏ p : P, G p (f p) := by
    rw [sum_image hinj]
    refine sum_congr rfl (fun n _ => ?_)
    rw [← prod_coe_sort P]
  rw [hR, hL]
  apply sum_le_sum_of_subset_of_nonneg
  · intro f hf
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hf
    rw [Fintype.mem_piFinset]
    intro p
    exact mem_range.2 ((hF n hn).2.2 p)
  · intro f _ _
    exact prod_nonneg (fun p _ => hG _ _)

/-! ### Partial sums over `n < M` -/

/-- The primes below `M`. -/
def PB (M : ℕ) : Finset ℕ := (range M).filter Nat.Prime

lemma PB_prime {M : ℕ} : ∀ p ∈ PB M, p.Prime := fun _ h => (mem_filter.1 h).2

lemma range_facts {M n : ℕ} (hn : n ∈ range M) (hn0 : n ≠ 0) :
    n.primeFactors ⊆ PB M ∧ ∀ p, n.factorization p < M := by
  have hnM := mem_range.1 hn
  exact ⟨fun p hp => mem_filter.2 ⟨mem_range.2 ((Nat.le_of_mem_primeFactors hp).trans_lt hnM),
    Nat.prime_of_mem_primeFactors hp⟩, fun p => (Nat.factorization_lt p hn0).trans hnM⟩

lemma euler_partial (c : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ range M, |eulerCoeff c n| * (n : ℝ) ^ (-κ) ≤
      ∏ p ∈ PB M, ∑ k ∈ range M, |localCoeff (eta p) (c p) k| * xw p ^ k := by
  have hne : ∀ n ∈ range M, |eulerCoeff c n| * (n : ℝ) ^ (-κ) ≠ 0 → n ≠ 0 := by
    rintro n - h rfl; simp [ec_zero] at h
  rw [← sum_filter_of_ne hne]
  calc ∑ n ∈ range M with n ≠ 0, |eulerCoeff c n| * (n : ℝ) ^ (-κ)
      = ∑ n ∈ range M with n ≠ 0,
          ∏ p ∈ PB M, (|localCoeff (eta p) (c p) (n.factorization p)| *
            xw p ^ (n.factorization p)) := by
        refine sum_congr rfl (fun n hn => ?_)
        obtain ⟨hnr, hn0⟩ := mem_filter.1 hn
        obtain ⟨hP, -⟩ := range_facts hnr hn0
        rw [euler_eq_prod c n hn0 _ hP, rpow_eq_prod n hn0 _ hP, abs_prod, ← prod_mul_distrib]
    _ ≤ _ := sum_le_prod_local (PB M) (fun p k => |localCoeff (eta p) (c p) k| * xw p ^ k)
          (fun p k => mul_nonneg (abs_nonneg _) (pow_nonneg (xw_nonneg p) k)) _ M
          (fun n hn => by
            obtain ⟨hnr, hn0⟩ := mem_filter.1 hn
            exact ⟨hn0, range_facts hnr hn0⟩)

/-- `∑_{n<M} |a(n)| n^{-κ} ≤ (1 - B)^{-1}` whenever `∑_{p<M} b_p ≤ B < 1`. -/
lemma euler_partial_le (c : ℕ → ℝ) (M : ℕ) {B : ℝ} (hB : B < 1)
    (hsum : ∑ p ∈ PB M, bloc (c p) (xw p) ≤ B) :
    ∑ n ∈ range M, |eulerCoeff c n| * (n : ℝ) ^ (-κ) ≤ 1 / (1 - B) := by
  have hb0 : ∀ p ∈ PB M, 0 ≤ bloc (c p) (xw p) := fun p _ => bloc_nonneg _ (xw_nonneg p)
  have hb1 : ∀ p ∈ PB M, bloc (c p) (xw p) < 1 := fun p hp =>
    ((single_le_sum hb0 hp).trans hsum).trans_lt hB
  refine (euler_partial c M).trans ?_
  refine (prod_le_prod₀ (fun p _ => sum_nonneg (fun k _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (xw_nonneg p) k)))
    (fun p hp => loc_sum_le (eta_abs_le p) (c p) (xw p) (xw_nonneg p) (hb1 p hp) M)).trans ?_
  refine (prod_inv_le (PB M) (fun p => bloc (c p) (xw p)) hb0 (fun p hp => (hb1 p hp).le)
    (hsum.trans_lt hB)).trans ?_
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

end EulerAux
end SF
