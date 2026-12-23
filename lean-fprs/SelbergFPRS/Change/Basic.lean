import SelbergFPRS.Params
import SelbergFPRS.Inputs

/-!
# Change module: basic tools

* `mf f`: the multiplicative function with local values `f p k` at `p^k` (with `f p 0 = 1`).
* Weights `x_p = p^{-κ}`, `n^{-κ} = ∏ x_p^{v_p(n)}`.
* Partial sums of multiplicative functions are bounded by products of local sums
  (`sum_le_prod_local`, copied from the degree-10 formalization).
* Splitting off the exact power of one prime (`mf_sum_vq_le`, `mf_sum_Ioc_vq_le`), as in the
  proofs of (7.17) and Lemma 8.1.
* A union bound and a counting lemma for sets with well-separated elements.
-/

noncomputable section
open Real Finset

namespace SF
namespace ChangeAux

/-! ### Multiplicative functions from local data -/

/-- The multiplicative function with value `f p k` at `p^k`. -/
def mf (f : ℕ → ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else n.factorization.prod f

@[simp] lemma mf_zero (f : ℕ → ℕ → ℝ) : mf f 0 = 0 := by simp [mf]

@[simp] lemma mf_one (f : ℕ → ℕ → ℝ) : mf f 1 = 1 := by simp [mf]

lemma mf_eq_prod' (f : ℕ → ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    mf f n = ∏ p ∈ n.primeFactors, f p (n.factorization p) := by
  rw [mf, if_neg hn, Finsupp.prod, Nat.support_factorization]

lemma mf_eq_prod (f : ℕ → ℕ → ℝ) (hf : ∀ p, f p 0 = 1) {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : n.primeFactors ⊆ S) : mf f n = ∏ p ∈ S, f p (n.factorization p) := by
  rw [mf_eq_prod' f hn]
  refine prod_subset hS (fun p _ hp => ?_)
  rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), hf]

lemma mf_mul (f : ℕ → ℕ → ℝ) {m n : ℕ} (h : m.Coprime n) : mf f (m * n) = mf f m * mf f n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [mf]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mf]
  rw [mf, mf, mf, if_neg (by positivity), if_neg hm.ne', if_neg hn.ne',
    Nat.factorization_mul_of_coprime h, Finsupp.prod_add_index_of_disjoint]
  rw [Nat.support_factorization, Nat.support_factorization]
  exact h.disjoint_primeFactors

lemma mf_prime_pow (f : ℕ → ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hf : f p 0 = 1) (k : ℕ) :
    mf f (p ^ k) = f p k := by
  rw [mf, if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow, Finsupp.prod_single_index hf]

lemma mf_prime (f : ℕ → ℕ → ℝ) {p : ℕ} (hp : p.Prime) (hf : f p 0 = 1) : mf f p = f p 1 := by
  simpa using mf_prime_pow f hp hf 1

lemma mf_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ p j, 0 ≤ f p j) (n : ℕ) : 0 ≤ mf f n := by
  unfold mf; split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun p _ => hf _ _

lemma mf_le_mf {f f' : ℕ → ℕ → ℝ} (hf : ∀ p j, 0 ≤ f p j) {n : ℕ}
    (h : ∀ p ∈ n.primeFactors, f p (n.factorization p) ≤ f' p (n.factorization p)) :
    mf f n ≤ mf f' n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [mf_eq_prod' f hn, mf_eq_prod' f' hn]
  exact Finset.prod_le_prod₀ (fun p _ => hf _ _) h

/-- `q^j m` with `q ∤ m`: `mf f (q^j m) = f q j · mf f m`. -/
lemma mf_ordProj (f : ℕ → ℕ → ℝ) (hf0 : ∀ p, f p 0 = 1) {q n : ℕ} (hq : q.Prime) (hn : n ≠ 0) :
    mf f n = f q (n.factorization q) * mf f (n / q ^ (n.factorization q)) := by
  have hcop : (q ^ (n.factorization q)).Coprime (n / q ^ (n.factorization q)) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hq hn)
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n q]
  rw [mf_mul f hcop, mf_prime_pow f hq (hf0 q)]

/-! ### Weights -/

/-- `x_p = p^{-κ}`. -/
def xw (p : ℕ) : ℝ := (p : ℝ) ^ (-κ)

lemma xw_nonneg (p : ℕ) : 0 ≤ xw p := Real.rpow_nonneg (Nat.cast_nonneg p) _

lemma rpow_eq_prod_gen (s : ℝ) (n : ℕ) (hn : n ≠ 0) (P : Finset ℕ) (hP : n.primeFactors ⊆ P) :
    (n : ℝ) ^ s = ∏ p ∈ P, ((p : ℝ) ^ s) ^ (n.factorization p) := by
  have hsupp : n.factorization.support ⊆ P := by rwa [Nat.support_factorization]
  have h1 : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _)]
    push_cast; rfl
  rw [h1, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  refine prod_congr rfl (fun p _ => ?_)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

/-- The weighted local data `f p k x_p^k`. -/
def fw (f : ℕ → ℕ → ℝ) (p k : ℕ) : ℝ := f p k * xw p ^ k

lemma fw_zero {f : ℕ → ℕ → ℝ} (hf : ∀ p, f p 0 = 1) (p : ℕ) : fw f p 0 = 1 := by
  simp [fw, hf]

lemma fw_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ p j, 0 ≤ f p j) (p k : ℕ) : 0 ≤ fw f p k :=
  mul_nonneg (hf p k) (pow_nonneg (xw_nonneg p) k)

/-- `mf f n · n^{-κ} = mf (fw f) n`. -/
lemma mf_mul_wt (f : ℕ → ℕ → ℝ) (n : ℕ) : mf f n * (n : ℝ) ^ (-κ) = mf (fw f) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [mf_eq_prod' f hn, mf_eq_prod' (fw f) hn, rpow_eq_prod_gen _ n hn _ subset_rfl,
    ← prod_mul_distrib]
  rfl

/-! ### Partial sums and products -/

/-- The primes below `M`. -/
def PB (M : ℕ) : Finset ℕ := (range M).filter Nat.Prime

lemma PB_prime {M : ℕ} : ∀ p ∈ PB M, p.Prime := fun _ h => (mem_filter.1 h).2

lemma range_facts {M n : ℕ} (hn : n ∈ range M) (hn0 : n ≠ 0) :
    n.primeFactors ⊆ PB M ∧ ∀ p, n.factorization p < M := by
  have hnM := mem_range.1 hn
  exact ⟨fun p hp => mem_filter.2 ⟨mem_range.2 ((Nat.le_of_mem_primeFactors hp).trans_lt hnM),
    Nat.prime_of_mem_primeFactors hp⟩, fun p => (Nat.factorization_lt p hn0).trans hnM⟩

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

/-- `∑_{n<M} mf f n ≤ ∏_{p<M} ∑_{k<M} f p k`. -/
lemma mf_sum_range_le (f : ℕ → ℕ → ℝ) (hf0 : ∀ p, f p 0 = 1) (hf : ∀ p j, 0 ≤ f p j) (M : ℕ) :
    ∑ n ∈ range M, mf f n ≤ ∏ p ∈ PB M, ∑ k ∈ range M, f p k := by
  have hne : ∀ n ∈ range M, mf f n ≠ 0 → n ≠ 0 := by
    rintro n - h rfl; simp at h
  rw [← sum_filter_of_ne hne]
  calc ∑ n ∈ range M with n ≠ 0, mf f n
      = ∑ n ∈ range M with n ≠ 0, ∏ p ∈ PB M, f p (n.factorization p) := by
        refine sum_congr rfl (fun n hn => ?_)
        obtain ⟨hnr, hn0⟩ := mem_filter.1 hn
        exact mf_eq_prod f hf0 hn0 (range_facts hnr hn0).1
    _ ≤ _ := sum_le_prod_local (PB M) f hf _ M (fun n hn => by
          obtain ⟨hnr, hn0⟩ := mem_filter.1 hn
          exact ⟨hn0, range_facts hnr hn0⟩)

lemma prod_one_add_le_exp (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ s, 0 ≤ a p) :
    ∏ p ∈ s, (1 + a p) ≤ Real.exp (∑ p ∈ s, a p) := by
  rw [Real.exp_sum]
  exact prod_le_prod₀ (fun p hp => by linarith [ha p hp]) (fun p _ => by
    linarith [Real.add_one_le_exp (a p)])

/-- Partial sums of `mf f` are bounded by `exp (∑_p λ_p)` if the local sums are `≤ 1 + λ_p`. -/
lemma mf_sum_le_exp (f : ℕ → ℕ → ℝ) (hf0 : ∀ p, f p 0 = 1) (hf : ∀ p j, 0 ≤ f p j) (M : ℕ)
    (lam : ℕ → ℝ) (hlam0 : ∀ p, 0 ≤ lam p)
    (hlam : ∀ p ∈ PB M, ∑ k ∈ Ico 1 M, f p k ≤ lam p) :
    ∑ n ∈ range M, mf f n ≤ Real.exp (∑ p ∈ PB M, lam p) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp; positivity
  refine (mf_sum_range_le f hf0 hf M).trans ((prod_le_prod₀ (fun p _ => sum_nonneg
    (fun k _ => hf p k)) (fun p hp => ?_)).trans (prod_one_add_le_exp _ lam (fun p _ => hlam0 p)))
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hM, hf0]
  linarith [hlam p hp]

/-- Splitting off the exact power of `q` (weighted sums). -/
lemma mf_sum_vq_le (f : ℕ → ℕ → ℝ) (hf0 : ∀ p, f p 0 = 1) (hf : ∀ p j, 0 ≤ f p j) {q : ℕ}
    (hq : q.Prime) (J : Finset ℕ) (M : ℕ) :
    ∑ n ∈ (range M).filter (fun n => n ≠ 0 ∧ n.factorization q ∈ J), mf f n ≤
      (∑ j ∈ J, f q j) * ∑ m ∈ range M, mf f m := by
  set F := (range M).filter (fun n => n ≠ 0 ∧ n.factorization q ∈ J)
  let φ : ℕ → ℕ × ℕ := fun n => (n.factorization q, n / q ^ (n.factorization q))
  have hinj : Set.InjOn φ F := by
    intro n hn m hm h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← Nat.ordProj_mul_ordCompl_eq_self n q, ← Nat.ordProj_mul_ordCompl_eq_self m q, h2, h1]
  have hval : ∀ n ∈ F, mf f n = f q (φ n).1 * mf f (φ n).2 := by
    intro n hn
    exact mf_ordProj f hf0 hq (mem_filter.1 hn).2.1
  calc ∑ n ∈ F, mf f n = ∑ n ∈ F, f q (φ n).1 * mf f (φ n).2 := sum_congr rfl hval
    _ = ∑ y ∈ F.image φ, f q y.1 * mf f y.2 :=
        (sum_image (f := fun y => f q y.1 * mf f y.2) hinj).symm
    _ ≤ ∑ y ∈ J ×ˢ range M, f q y.1 * mf f y.2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
          obtain ⟨hnM, -, hnJ⟩ := mem_filter.1 hn
          refine mem_product.2 ⟨hnJ, mem_range.2 ?_⟩
          exact (Nat.div_le_self _ _).trans_lt (mem_range.1 hnM)
        · intro y _ _
          exact mul_nonneg (hf _ _) (mf_nonneg hf _)
    _ = _ := by rw [sum_product, sum_mul_sum]

/-- Splitting off the exact power `q^j` on an interval. -/
lemma mf_sum_Ioc_vq_le (f : ℕ → ℕ → ℝ) (hf0 : ∀ p, f p 0 = 1) (hf : ∀ p j, 0 ≤ f p j) {q : ℕ}
    (hq : q.Prime) (j a b : ℕ) :
    ∑ n ∈ (Ioc a b).filter (fun n => n.factorization q = j), mf f n ≤
      f q j * ∑ m ∈ Ioc (a / q ^ j) (b / q ^ j), mf f m := by
  set F := (Ioc a b).filter (fun n => n.factorization q = j)
  have hq0 : 0 < q ^ j := pow_pos hq.pos j
  let φ : ℕ → ℕ := fun n => n / q ^ j
  have hdvd : ∀ n ∈ F, q ^ j ∣ n := by
    intro n hn
    obtain ⟨-, hj⟩ := mem_filter.1 hn
    rw [← hj]; exact Nat.ordProj_dvd n q
  have hinj : Set.InjOn φ F := by
    intro n hn m hm h
    simp only [φ] at h
    rw [← Nat.div_mul_cancel (hdvd n hn), ← Nat.div_mul_cancel (hdvd m hm), h]
  have hval : ∀ n ∈ F, mf f n = f q j * mf f (φ n) := by
    intro n hn
    obtain ⟨hnI, hj⟩ := mem_filter.1 hn
    have hn0 : n ≠ 0 := by have := (mem_Ioc.1 hnI).1; omega
    rw [mf_ordProj f hf0 hq hn0, hj]
  calc ∑ n ∈ F, mf f n = ∑ n ∈ F, f q j * mf f (φ n) := sum_congr rfl hval
    _ = ∑ m ∈ F.image φ, f q j * mf f m :=
        (sum_image (f := fun m => f q j * mf f m) hinj).symm
    _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hf _ _)
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨n, hn, rfl⟩ := mem_image.1 hm
          obtain ⟨hnI, -⟩ := mem_filter.1 hn
          obtain ⟨h1, h2⟩ := mem_Ioc.1 hnI
          refine mem_Ioc.2 ⟨?_, Nat.div_le_div_right h2⟩
          rw [Nat.div_lt_iff_lt_mul hq0, Nat.div_mul_cancel (hdvd n hn)]
          exact h1
        · intro m _ _
          exact mf_nonneg hf _

/-! ### Union bound and counting -/

lemma sum_biUnion_le' {ι : Type*} [DecidableEq ι] (B : Finset ι) (Ai : ι → Finset ℕ) (h : ℕ → ℝ)
    (hh : ∀ n, 0 ≤ h n) : ∑ n ∈ B.biUnion Ai, h n ≤ ∑ i ∈ B, ∑ n ∈ Ai i, h n := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [biUnion_insert, sum_insert has]
    have h1 := sum_union_inter (s₁ := Ai a) (s₂ := s.biUnion Ai) (f := h)
    have h2 : 0 ≤ ∑ n ∈ Ai a ∩ s.biUnion Ai, h n := sum_nonneg fun n _ => hh n
    linarith

/-- Union bound for a `0/1`-type indicator. -/
lemma sum_ind_le_union {ι : Type*} (A : Finset ℕ) (B : Finset ι) (Ai : ι → Finset ℕ)
    (h ind : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (hind0 : ∀ n, 0 ≤ ind n) (hind1 : ∀ n, ind n ≤ 1)
    (hcov : ∀ n ∈ A, ind n ≠ 0 → ∃ i ∈ B, n ∈ Ai i) :
    ∑ n ∈ A, h n * ind n ≤ ∑ i ∈ B, ∑ n ∈ Ai i, h n := by
  classical
  have hne : ∀ n ∈ A, h n * ind n ≠ 0 → ind n ≠ 0 := fun n _ h' h0 => h' (by rw [h0, mul_zero])
  calc ∑ n ∈ A, h n * ind n = ∑ n ∈ A.filter (fun n => ind n ≠ 0), h n * ind n :=
        (sum_filter_of_ne hne).symm
    _ ≤ ∑ n ∈ A.filter (fun n => ind n ≠ 0), h n :=
        sum_le_sum fun n _ => by nlinarith [hh n, hind0 n, hind1 n]
    _ ≤ ∑ n ∈ B.biUnion Ai, h n := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          obtain ⟨hnA, hn0⟩ := mem_filter.1 hn
          obtain ⟨i, hi, hni⟩ := hcov n hnA hn0
          exact mem_biUnion.2 ⟨i, hi, hni⟩
        · intro n _ _; exact hh n
    _ ≤ _ := sum_biUnion_le' B Ai h hh

/-- A finite set of naturals whose elements are pairwise at distance `≥ D` relative to `L`. -/
lemma card_le_of_spread (S : Finset ℕ) {D L : ℝ} (hD : 0 < D) (hL : 0 ≤ L)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → ((b : ℝ) - a) * D ≤ L) : (S.card : ℝ) ≤ L / D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  set a := S.min' hne
  set b := S.max' hne
  have hsub : S ⊆ Icc a b := fun x hx => mem_Icc.2 ⟨S.min'_le x hx, S.le_max' x hx⟩
  have hcard : (S.card : ℝ) ≤ (b : ℝ) - a + 1 := by
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have hab : a ≤ b := S.min'_le_max' hne
    have : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) - a + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← this]; exact_mod_cast h1
  rcases eq_or_lt_of_le (S.min'_le_max' hne) with hab | hab
  · have hab' : a = b := hab
    have h1 : (S.card : ℝ) ≤ 1 := by rw [hab'] at hcard; simpa using hcard
    have : 0 ≤ L / D := div_nonneg hL hD.le
    linarith
  · have := h a (S.min'_mem hne) b (S.max'_mem hne) hab
    have : (b : ℝ) - a ≤ L / D := by rw [le_div_iff₀ hD]; exact this
    linarith

/-! ### Geometric bounds for the local majorants -/

lemma choose_le_pow (j : ℕ) : 4 * ((j + 7).choose 7 : ℝ) ≤ 512 * 2 ^ j := by
  have h := Nat.choose_le_two_pow (j + 7) 7
  have : ((j + 7).choose 7 : ℝ) ≤ 2 ^ (j + 7) := by exact_mod_cast h
  rw [pow_add] at this
  norm_num at this ⊢
  linarith

lemma geom_choose_le (m M : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    ∑ k ∈ Ico m M, 4 * ((k + 7).choose 7 : ℝ) * x ^ k ≤ 1024 * (2 * x) ^ m := by
  calc ∑ k ∈ Ico m M, 4 * ((k + 7).choose 7 : ℝ) * x ^ k
      ≤ ∑ k ∈ Ico m M, 512 * (2 * x) ^ k := by
        refine sum_le_sum fun k _ => ?_
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (choose_le_pow k) (pow_nonneg hx0 k)
    _ = 512 * ∑ k ∈ Ico m M, (2 * x) ^ k := by rw [mul_sum]
    _ ≤ 512 * ((2 * x) ^ m / (1 - 2 * x)) := by
        gcongr
        exact geom_sum_Ico_le_of_lt_one (by linarith) (by linarith)
    _ ≤ 1024 * (2 * x) ^ m := by
        have h1 : 0 ≤ (2 * x) ^ m := pow_nonneg (by linarith) m
        have h2 : (2 * x) ^ m / (1 - 2 * x) ≤ 2 * (2 * x) ^ m := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        linarith

lemma choose3_le_choose7 (j : ℕ) : ((j + 3).choose 3 : ℝ) ≤ ((j + 7).choose 7 : ℝ) := by
  have h1 : (j + 3).choose 3 = (j + 3).choose j := (Nat.choose_symm_add).symm
  have h2 : (j + 7).choose 7 = (j + 7).choose j := (Nat.choose_symm_add).symm
  have : (j + 3).choose j ≤ (j + 7).choose j := Nat.choose_le_choose j (by omega)
  exact_mod_cast (h1 ▸ h2 ▸ this)

/-! ### Real-variable facts -/

/-- `log p ≤ c p^a` eventually. -/
lemma eventually_log_le (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ c * x ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound hc
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have h1 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h2 : 0 ≤ x ^ a := Real.rpow_nonneg (by linarith) a
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hx
  exact hx

end ChangeAux
end SF
