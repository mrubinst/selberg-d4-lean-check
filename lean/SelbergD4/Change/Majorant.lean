import SelbergD4.Change.Basic

/-!
# Change module: local majorants

A *local majorant* (`LocMaj P S f`) is local data `f p j` of the shape of the majorants `g` of
(7.11)–(7.12) and `G₀` of the proof of Lemma 8.2: at the primes of a set `S` (all `> P`) the
values are `f p 1 ≤ 2`, `f p j ≤ 4 binom(j+7,7)`, with `∑_{p ∈ S} f p 1 p^{-κ} ≤ 5`; at the other
primes `f p j ≤ 1_{4 ∣ j}`. For such `f`, `G = mf f`:
* `G ≤ 4^ω τ₈` (the hypothesis of Shiu's theorem (2.4)), and Shiu gives `∑_{X-H<n≤X} G ≪ H/log X`;
* `G(n) ≤ n^{1/500}` once `P ≥ 2^5000`;
* `∑_n G(n) n^{-κ} ≤ C_W` (an absolute constant), as in (7.12);
* the multiples of cubes of primes `> P` have weighted mass `≤ 16384 C_W / P`, as in (7.17).
-/

noncomputable section
open Real Finset
open scoped Classical

namespace SD4
namespace ChangeAux

/-- Local majorant data (see the module docstring). -/
structure LocMaj (P : ℝ) (S : ℕ → Prop) (f : ℕ → ℕ → ℝ) : Prop where
  zero : ∀ p, f p 0 = 1
  nonneg : ∀ p j, 0 ≤ f p j
  one : ∀ p, f p 1 ≤ 2
  le : ∀ p j, 1 ≤ j → f p j ≤ 4 * ((j + 7).choose 7 : ℝ)
  out : ∀ p j, ¬ S p → f p j ≤ if 4 ∣ j then 1 else 0
  big : ∀ p, S p → p.Prime → P < p
  sum1 : ∀ F : Finset ℕ, ∑ p ∈ F.filter (fun p => S p ∧ p.Prime), f p 1 * xw p ≤ 5

/-- The generic majorant: `h1 p` at `p ∈ S`, `4 binom(j+7,7)` at `p^j` (`j ≥ 2`, `p ∈ S`),
`1_{4 ∣ j}` elsewhere. -/
def gloc (S : ℕ → Prop) (h1 : ℕ → ℝ) (p j : ℕ) : ℝ :=
  if j = 0 then 1 else if S p then (if j = 1 then h1 p else 4 * ((j + 7).choose 7 : ℝ))
    else (if 4 ∣ j then 1 else 0)

lemma one_le_four_choose (j : ℕ) : (1 : ℝ) ≤ 4 * ((j + 7).choose 7 : ℝ) := by
  have : (1 : ℝ) ≤ ((j + 7).choose 7 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  linarith

lemma gloc_locMaj (P : ℝ) (S : ℕ → Prop) (h1 : ℕ → ℝ) (h0 : ∀ p, 0 ≤ h1 p)
    (h2 : ∀ p, h1 p ≤ 2) (hbig : ∀ p, S p → p.Prime → P < p)
    (hsum : ∀ F : Finset ℕ, ∑ p ∈ F.filter (fun p => S p ∧ p.Prime), h1 p * xw p ≤ 5) :
    LocMaj P S (gloc S h1) where
  zero p := by simp [gloc]
  nonneg p j := by
    unfold gloc
    split_ifs <;> first | exact h0 p | positivity | norm_num
  one p := by
    by_cases hS : S p <;> simp [gloc, hS, h2 p]
  le p j hj := by
    unfold gloc
    have := one_le_four_choose j
    split_ifs with ha hb hc hd
    · omega
    · subst hc; have := h2 p; norm_num [Nat.choose] at this ⊢; linarith
    · exact le_rfl
    · exact this
    · linarith
  out p j hS := by
    unfold gloc
    split_ifs <;> simp_all
  big := hbig
  sum1 F := by
    refine le_trans (le_of_eq (sum_congr rfl fun p hp => ?_)) (hsum F)
    have : S p := (mem_filter.1 hp).2.1
    simp [gloc, this]

/-! ### Indicators -/

/-- `1` if `q^3 ∣ n` for some prime `q > P`. -/
def cubeInd (P : ℝ) (n : ℕ) : ℝ :=
  if ∃ q ∈ n.primeFactors, P < q ∧ 3 ≤ n.factorization q then 1 else 0

/-- `1` if `n` is a fourth power. -/
def fourthInd (n : ℕ) : ℝ := if ∃ k ∈ range (n + 1), k ^ 4 = n then 1 else 0

/-- The terms `n = k⁴ q` (`k ≥ 2`, `q > Y` prime) of Lemma 8.2, weighted by `|d_q|`. -/
def T1 (Y : ℕ) (d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 2 n, ∑ q ∈ range (n + 1), if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0

lemma cubeInd_nonneg (P : ℝ) (n : ℕ) : 0 ≤ cubeInd P n := by unfold cubeInd; split_ifs <;> norm_num
lemma cubeInd_le_one (P : ℝ) (n : ℕ) : cubeInd P n ≤ 1 := by unfold cubeInd; split_ifs <;> norm_num
lemma fourthInd_nonneg (n : ℕ) : 0 ≤ fourthInd n := by unfold fourthInd; split_ifs <;> norm_num
lemma fourthInd_le_one (n : ℕ) : fourthInd n ≤ 1 := by unfold fourthInd; split_ifs <;> norm_num

/-! ### Pointwise bounds -/

namespace LocMaj

variable {P : ℝ} {S : ℕ → Prop} {f : ℕ → ℕ → ℝ}

lemma mf_le_tau8w (hf : LocMaj P S f) {n : ℕ} (hn : 0 < n) : mf f n ≤ tau8w n := by
  rw [mf_eq_prod' f hn.ne', tau8w, Finsupp.prod, Nat.support_factorization]
  refine prod_le_prod₀ (fun p _ => hf.nonneg _ _) (fun p hp => hf.le _ _ ?_)
  exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
    (Nat.dvd_of_mem_primeFactors hp)

lemma rpow_ge_1024 {p : ℝ} (hp : (2 : ℝ) ^ 5000 ≤ p) : (1024 : ℝ) ≤ p ^ ((1 : ℝ) / 500) := by
  have h : (1024 : ℝ) = ((1024 : ℝ) ^ (500 : ℕ)) ^ ((1 : ℝ) / 500) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h]
  have e : (1024 : ℝ) ^ (500 : ℕ) = 2 ^ 5000 := by
    rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_mul]
  exact Real.rpow_le_rpow (by positivity) (by rw [e]; exact hp) (by norm_num)

lemma pow_bound (j : ℕ) (hj : 1 ≤ j) : (512 : ℝ) * 2 ^ j ≤ 1024 ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [pow_succ, pow_succ]
  have : (2 : ℝ) ^ i ≤ 1024 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
  nlinarith

/-- `G(n) ≤ n^{1/500}` (the bound `G(n) ≪ p^{0.002}` of Lemma 8.1). -/
lemma mf_le_rpow (hf : LocMaj P S f) (hP : (2 : ℝ) ^ 5000 ≤ P) {n : ℕ} (hn : n ≠ 0) :
    mf f n ≤ (n : ℝ) ^ ((1 : ℝ) / 500) := by
  rw [mf_eq_prod' f hn, rpow_eq_prod_gen _ n hn _ subset_rfl]
  refine prod_le_prod₀ (fun p _ => hf.nonneg _ _) (fun p hp => ?_)
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hj : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  set j := n.factorization p
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
  by_cases hS : S p
  · have hPp := hf.big p hS hpp
    have h1024 := rpow_ge_1024 (show (2 : ℝ) ^ 5000 ≤ p by linarith)
    calc f p j ≤ 4 * ((j + 7).choose 7 : ℝ) := hf.le p j hj
      _ ≤ 512 * 2 ^ j := choose_le_pow j
      _ ≤ 1024 ^ j := pow_bound j hj
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1024 j
  · have h1 : f p j ≤ 1 := (hf.out p j hS).trans (by split_ifs <;> norm_num)
    exact h1.trans (one_le_pow₀ (Real.one_le_rpow hp1 (by norm_num)))

/-! ### Weighted sums (7.12), (7.17) -/

lemma summable_Z2 : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * κ))) :=
  Real.summable_nat_rpow.mpr (by unfold κ; norm_num)

/-- `Z₂ = ∑ n^{-2κ}`. -/
def Z2 : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(2 * κ))

/-- The absolute constant `C_W` bounding `∑ G(n) n^{-κ}`. -/
def CW : ℝ := Real.exp (5 + 4096 * Z2)

lemma CW_pos : 0 < CW := Real.exp_pos _

lemma xw_sq (p : ℕ) : xw p ^ 2 = (p : ℝ) ^ (-(2 * κ)) := by
  unfold xw
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; push_cast; ring

lemma xw_le_quarter {p : ℕ} {P : ℝ} (hP : 16 ≤ P) (hp : P < p) : xw p ≤ 1 / 4 := by
  unfold xw
  have hp16 : (16 : ℝ) ≤ p := by linarith
  have h1 : (p : ℝ) ^ (-κ) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold κ; norm_num)
  have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp16 (by norm_num)
  have h3 : (16 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num), show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

lemma xw_le_three_quarters {p : ℕ} (hp : p.Prime) : xw p ≤ 3 / 4 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hsq : xw p ^ 2 ≤ 1 / 2 := by
    rw [xw_sq]
    have h1 : (p : ℝ) ^ (-(2 * κ)) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by unfold κ; norm_num)
    rw [Real.rpow_neg_one] at h1
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h2
    linarith
  nlinarith [xw_nonneg p]

lemma xw_le_one {p : ℕ} (hp : p.Prime) : xw p ≤ 1 := (xw_le_three_quarters hp).trans (by norm_num)

/-- The local sums of a majorant. -/
lemma local_sum_le (hf : LocMaj P S f) (hP : 16 ≤ P) {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ∑ k ∈ Ico 1 M, fw f p k ≤
      (if S p ∧ p.Prime then f p 1 * xw p else 0) + 4096 * xw p ^ 2 := by
  have hx0 := xw_nonneg p
  by_cases hS : S p
  · have hx := xw_le_quarter hP (hf.big p hS hp)
    rw [if_pos ⟨hS, hp⟩]
    rcases lt_or_ge 1 M with hM | hM
    · rw [sum_eq_sum_Ico_succ_bot hM]
      have h2 : ∑ k ∈ Ico 2 M, fw f p k ≤ 4096 * xw p ^ 2 := by
        calc ∑ k ∈ Ico 2 M, fw f p k ≤ ∑ k ∈ Ico 2 M, 4 * ((k + 7).choose 7 : ℝ) * xw p ^ k :=
              sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
                (hf.le p k (by have := (mem_Ico.1 hk).1; omega)) (pow_nonneg hx0 k)
          _ ≤ 1024 * (2 * xw p) ^ 2 := geom_choose_le 2 M hx0 hx
          _ = 4096 * xw p ^ 2 := by ring
      simp only [fw, pow_one] at h2 ⊢
      linarith
    · rw [Ico_eq_empty (by omega), sum_empty]
      have := mul_nonneg (hf.nonneg p 1) hx0
      positivity
  · rw [if_neg (fun h => hS h.1), zero_add]
    have hx := xw_le_three_quarters hp
    have hz : ∀ k ∈ Ico 1 M, k ∉ Ico 4 M → fw f p k = 0 := by
      intro k hk hk4
      have hk1 := (mem_Ico.1 hk).1
      have hkM := (mem_Ico.1 hk).2
      have hk3 : k < 4 := by by_contra h; exact hk4 (mem_Ico.2 ⟨by omega, hkM⟩)
      have h4 : ¬ 4 ∣ k := fun h => by obtain ⟨m, rfl⟩ := h; omega
      have := hf.out p k hS
      rw [if_neg h4] at this
      have : f p k = 0 := le_antisymm this (hf.nonneg p k)
      simp [fw, this]
    rw [← sum_subset (fun k hk => mem_Ico.2 ⟨by have := (mem_Ico.1 hk).1; omega,
      (mem_Ico.1 hk).2⟩) hz]
    calc ∑ k ∈ Ico 4 M, fw f p k ≤ ∑ k ∈ Ico 4 M, xw p ^ k := by
          refine sum_le_sum fun k _ => ?_
          have : f p k ≤ 1 := (hf.out p k hS).trans (by split_ifs <;> norm_num)
          unfold fw
          calc f p k * xw p ^ k ≤ 1 * xw p ^ k :=
                mul_le_mul_of_nonneg_right this (pow_nonneg hx0 k)
            _ = _ := one_mul _
      _ ≤ xw p ^ 4 / (1 - xw p) := geom_sum_Ico_le_of_lt_one hx0 (by linarith)
      _ ≤ 4096 * xw p ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          have h1 : xw p ^ 4 ≤ xw p ^ 2 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
          have h2 : 0 ≤ xw p ^ 2 := by positivity
          nlinarith

/-- (7.12): `∑_{n<M} G(n) n^{-κ} ≤ C_W`. -/
lemma wsum_le (hf : LocMaj P S f) (hP : 16 ≤ P) (M : ℕ) :
    ∑ n ∈ range M, mf f n * (n : ℝ) ^ (-κ) ≤ CW := by
  simp_rw [mf_mul_wt]
  have hf0 : ∀ p, fw f p 0 = 1 := fw_zero hf.zero
  set lam : ℕ → ℝ := fun p => (if S p ∧ p.Prime then f p 1 * xw p else 0) + 4096 * xw p ^ 2
  have hlam0 : ∀ p, 0 ≤ lam p := fun p => by
    have := mul_nonneg (hf.nonneg p 1) (xw_nonneg p)
    simp only [lam]; split_ifs <;> positivity
  refine (mf_sum_le_exp (fw f) hf0 (fw_nonneg hf.nonneg) M lam hlam0
    (fun p hp => local_sum_le hf hP (PB_prime p hp) M)).trans ?_
  unfold CW
  refine Real.exp_le_exp.2 ?_
  simp only [lam, sum_add_distrib]
  have h1 : ∑ p ∈ PB M, (if S p ∧ p.Prime then f p 1 * xw p else 0) ≤ 5 := by
    rw [← sum_filter]; exact hf.sum1 _
  have h2 : ∑ p ∈ PB M, 4096 * xw p ^ 2 ≤ 4096 * Z2 := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp_rw [xw_sq]
    calc ∑ p ∈ PB M, (p : ℝ) ^ (-(2 * κ)) ≤ ∑ p ∈ range M, (p : ℝ) ^ (-(2 * κ)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun i _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ Z2 := summable_Z2.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith

lemma xw_cube_le {q : ℕ} (hq : 1 ≤ q) : xw q ^ 3 ≤ ((q : ℝ) ^ 2)⁻¹ := by
  unfold xw
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast,
    ← Real.rpow_neg_one, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hq1 (by unfold κ; norm_num)

/-- (7.17), cube part: the multiples of `q^3`, `q > P`, have weighted mass `≤ 16384 C_W / P`. -/
lemma wsum_cube_le (hf : LocMaj P S f) (hP : 16 ≤ P) (M : ℕ) :
    ∑ n ∈ range M, mf f n * cubeInd P n * (n : ℝ) ^ (-κ) ≤ 16384 * CW / P := by
  have hP0 : 0 < P := by linarith
  have hf0 : ∀ p, fw f p 0 = 1 := fw_zero hf.zero
  have hfn := fw_nonneg hf.nonneg
  have e1 : ∀ n, mf f n * cubeInd P n * (n : ℝ) ^ (-κ) = mf (fw f) n * cubeInd P n := by
    intro n; rw [← mf_mul_wt]; ring
  simp_rw [e1]
  set B := (PB M).filter (fun q : ℕ => P < (q : ℝ))
  refine (sum_ind_le_union (range M) B
    (fun q => (range M).filter (fun n => n ≠ 0 ∧ n.factorization q ∈ Ico 3 M))
    (mf (fw f)) (cubeInd P) (mf_nonneg hfn) (cubeInd_nonneg P) (cubeInd_le_one P) ?_).trans ?_
  · intro n hn hind
    have hex : ∃ q ∈ n.primeFactors, P < q ∧ 3 ≤ n.factorization q := by
      by_contra h; exact hind (by unfold cubeInd; rw [if_neg h])
    obtain ⟨q, hq, hPq, h3⟩ := hex
    have hn0 : n ≠ 0 := by rintro rfl; simp at hq
    obtain ⟨hsub, hlt⟩ := range_facts hn hn0
    exact ⟨q, mem_filter.2 ⟨hsub hq, hPq⟩, mem_filter.2 ⟨hn, hn0, mem_Ico.2 ⟨h3, hlt q⟩⟩⟩
  · calc ∑ q ∈ B, ∑ n ∈ (range M).filter (fun n => n ≠ 0 ∧ n.factorization q ∈ Ico 3 M),
            mf (fw f) n
        ≤ ∑ q ∈ B, (8192 * ((q : ℝ) ^ 2)⁻¹) * CW := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hqM, hPq⟩ := mem_filter.1 hq
          have hqp := PB_prime q hqM
          refine (mf_sum_vq_le (fw f) hf0 hfn hqp (Ico 3 M) M).trans ?_
          have hW : ∑ m ∈ range M, mf (fw f) m ≤ CW := by
            have := wsum_le hf hP M; simp_rw [mf_mul_wt] at this; exact this
          have hloc : ∑ j ∈ Ico 3 M, fw f q j ≤ 8192 * ((q : ℝ) ^ 2)⁻¹ := by
            have hx0 := xw_nonneg q
            have hx := xw_le_quarter hP hPq
            calc ∑ j ∈ Ico 3 M, fw f q j ≤ ∑ j ∈ Ico 3 M, 4 * ((j + 7).choose 7 : ℝ) * xw q ^ j :=
                  sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
                    (hf.le q k (by have := (mem_Ico.1 hk).1; omega)) (pow_nonneg hx0 k)
              _ ≤ 1024 * (2 * xw q) ^ 3 := geom_choose_le 3 M hx0 hx
              _ = 8192 * xw q ^ 3 := by ring
              _ ≤ 8192 * ((q : ℝ) ^ 2)⁻¹ := by
                  have := xw_cube_le hqp.one_lt.le; linarith
          have hS0 : 0 ≤ ∑ j ∈ Ico 3 M, fw f q j := sum_nonneg fun j _ => hfn q j
          have hW0 : 0 ≤ ∑ m ∈ range M, mf (fw f) m := sum_nonneg fun m _ => mf_nonneg hfn m
          calc (∑ j ∈ Ico 3 M, fw f q j) * ∑ m ∈ range M, mf (fw f) m
              ≤ (8192 * ((q : ℝ) ^ 2)⁻¹) * ∑ m ∈ range M, mf (fw f) m :=
                mul_le_mul_of_nonneg_right hloc hW0
            _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = 8192 * CW * ∑ q ∈ B, ((q : ℝ) ^ 2)⁻¹ := by rw [mul_sum]; congr 1; ext q; ring
      _ ≤ 8192 * CW * (2 / P) := by
          refine mul_le_mul_of_nonneg_left ?_ (by have := CW_pos; positivity)
          have hsub : B ⊆ Ioo ⌊P⌋₊ M := by
            intro q hq
            obtain ⟨hqM, hPq⟩ := mem_filter.1 hq
            exact mem_Ioo.2 ⟨(Nat.floor_lt hP0.le).2 hPq, mem_range.1 (mem_filter.1 hqM).1⟩
          calc ∑ q ∈ B, ((q : ℝ) ^ 2)⁻¹ ≤ ∑ q ∈ Ioo ⌊P⌋₊ M, ((q : ℝ) ^ 2)⁻¹ :=
                sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
            _ ≤ 2 / ((⌊P⌋₊ : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
            _ ≤ 2 / P := div_le_div_of_nonneg_left (by norm_num) hP0
                (Nat.lt_floor_add_one P).le
      _ = 16384 * CW / P := by ring

end LocMaj

/-! ### Shiu's theorem for majorants -/

/-- (2.4) applied to `G = mf f` for a local majorant `f`. -/
lemma shiu_maj (hSh : ShiuBound) : ∃ CS X₀ : ℝ, 0 ≤ CS ∧ 2 ≤ X₀ ∧
    ∀ (P : ℝ) (S : ℕ → Prop) (f : ℕ → ℕ → ℝ), LocMaj P S f →
      ∀ X H : ℝ, X₀ ≤ X → X ^ ((1 : ℝ) / 4) ≤ H → H ≤ X →
        ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n ≤ CS * H / Real.log X := by
  obtain ⟨C, X₀, hC⟩ := hSh
  refine ⟨max C 0 * Real.exp 5, max X₀ 2, by positivity, le_max_right _ _, ?_⟩
  intro P S f hf X H hX hH1 hH2
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hH0 : 0 ≤ H := (Real.rpow_nonneg (by linarith) _).trans hH1
  have hsum := hC (mf f) (mf_one f) (fun m n h => mf_mul f h) (mf_nonneg hf.nonneg)
    (fun n hn => hf.mf_le_tau8w hn) X H ((le_max_left _ _).trans hX) hH1 hH2
  have hE : ∑ q ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, mf f q / q ≤ 5 := by
    calc ∑ q ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, mf f q / q
        ≤ ∑ q ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, (if S q then f q 1 * xw q else 0) := by
          refine sum_le_sum fun q hq => ?_
          have hqp := (mem_filter.1 hq).2
          rw [mf_prime f hqp (hf.zero q)]
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqp.one_lt.le
          split_ifs with hS
          · rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ (hf.nonneg q 1)
            unfold xw
            rw [← Real.rpow_neg_one]
            exact Real.rpow_le_rpow_of_exponent_le hq1 (by unfold κ; norm_num)
          · have := hf.out q 1 hS
            norm_num at this
            have : f q 1 = 0 := le_antisymm this (hf.nonneg q 1)
            simp [this]
      _ = ∑ q ∈ ((Finset.Iic ⌊X⌋₊).filter Nat.Prime).filter S, f q 1 * xw q := by
          rw [sum_filter (s := (Finset.Iic ⌊X⌋₊).filter Nat.Prime)]
      _ ≤ 5 := by
          rw [filter_filter]
          have := hf.sum1 (Finset.Iic ⌊X⌋₊)
          simp_rw [and_comm (a := Nat.Prime _)] at this ⊢
          exact this
  have hHl : 0 ≤ H / Real.log X := div_nonneg hH0 hlog.le
  calc ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n
      ≤ C * H / Real.log X *
          Real.exp (∑ q ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, mf f q / q) := hsum
    _ = C * (H / Real.log X) *
          Real.exp (∑ q ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime, mf f q / q) := by ring
    _ ≤ max C 0 * (H / Real.log X) * Real.exp 5 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hHl)
          (Real.exp_le_exp.2 hE) (Real.exp_pos _).le
          (mul_nonneg (le_max_right _ _) hHl)
    _ = max C 0 * Real.exp 5 * H / Real.log X := by ring

end ChangeAux
end SD4
