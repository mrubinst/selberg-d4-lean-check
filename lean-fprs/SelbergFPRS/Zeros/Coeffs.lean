import SelbergFPRS.Zeros.Value
import SelbergFPRS.Primes
import SelbergFPRS.Euler

/-!
# The coefficients below `Y` ((7.8) and (10.11))

For `n < Y` only the prescribed coefficients matter: `a(m⁴) = λ(m)`, `a(q m⁴) = c_q λ(m)` for
`q ∈ 𝒫`, and `a(n) = 0` otherwise (a repeated block prime, or two block primes, would give
`n > P² > Y`). Here `λ` is completely multiplicative with `λ(p) = -χ(p)` (§13.2, before (13.5)):
at a prime `p ≤ Y` outside the block `c_p = 0`, and Lemma 13.2 (c), i.e. (13.4), gives
`a(p^{4j}) = (-χ(p))^j`. Hence `S(σ) = Z₁(σ) + ∑_{q ∈ 𝒫} c_q q^{-σ} Z_q(σ)` with
`Z_q(σ) = ∑_{m ≥ 1, q m⁴ < Y} λ(m) m^{-4σ}`, the truncations of `Z(4σ)` of (13.5).
-/

noncomputable section
open Real Filter

namespace SF.Zeros

/-- The facts about the prescribed block and the variable coefficients used here. -/
structure CoefHyp (Y : ℕ) (c : ℕ → ℝ) : Prop where
  Y2 : 2 ≤ Y
  csupp : ∀ n, c n ≠ 0 → n.Prime ∧ Y < n
  blk : ∀ q ∈ block Y, q.Prime ∧ Pr Y < q ∧ (q : ℝ) ≤ 2 * Pr Y ∧ q < Y
  card : 0 < (block Y).card
  big : (Y : ℝ) < Pr Y ^ 2

variable {Y : ℕ} {c : ℕ → ℝ}

theorem CoefHyp.Ppos (h : CoefHyp Y c) : 0 < Pr Y := by
  unfold Pr; have : (0 : ℝ) < Y := by have := h.Y2; positivity
  positivity

theorem CoefHyp.c_small (h : CoefHyp Y c) {n : ℕ} (hn : n ≤ Y) : c n = 0 := by
  by_contra hc; have := (h.csupp n hc).2; omega

theorem CoefHyp.cTot_small (h : CoefHyp Y c) {p : ℕ} (hp : p ≤ Y) : cTot Y c p = cPlant Y p := by
  simp [cTot, h.c_small hp]

theorem cPlant_out {p : ℕ} (hp : p ∉ block Y) : cPlant Y p = 0 := by simp [cPlant, hp]

/-- A block prime has `q² > Y`. -/
theorem CoefHyp.sq_gt (h : CoefHyp Y c) {q : ℕ} (hq : q ∈ block Y) : Y < q ^ 2 := by
  have h1 := (h.blk q hq).2.1
  have hP := h.Ppos
  have : (Y : ℝ) < (q : ℝ) ^ 2 := h.big.trans (by gcongr)
  exact_mod_cast this

/-- Two block primes have product `> Y`. -/
theorem CoefHyp.mul_gt (h : CoefHyp Y c) {p q : ℕ} (hp : p ∈ block Y) (hq : q ∈ block Y) :
    Y < p * q := by
  have h1 := (h.blk p hp).2.1
  have h2 := (h.blk q hq).2.1
  have hP := h.Ppos
  have : (Y : ℝ) < (p : ℝ) * q := h.big.trans (by rw [sq]; exact mul_lt_mul'' h1 h2 hP.le hP.le)
  exact_mod_cast this

/-- A block prime does not divide `m` when `m⁴ < Y`. -/
theorem CoefHyp.not_dvd (h : CoefHyp Y c) {q m : ℕ} (hq : q ∈ block Y) (hm : 0 < m)
    (hmY : m ^ 4 < Y) : ¬ q ∣ m := by
  intro hd
  have h1 : q ≤ m := Nat.le_of_dvd hm hd
  have h2 := h.sq_gt hq
  have : q ^ 2 ≤ m ^ 4 := by
    calc q ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
  omega

theorem exists_fourth {n : ℕ} (hn : n ≠ 0) (h : ∀ p, 4 ∣ n.factorization p) :
    ∃ m, n = m ^ 4 := by
  refine ⟨n.factorization.prod fun p k => p ^ (k / 4), ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul, Nat.div_mul_cancel (h p)]

/-! ### The completely multiplicative function `λ` (§13.2, (13.5)) -/

/-- `λ(m) = ∏_{p^j ∥ m} (-χ(p))^j`: completely multiplicative, `λ(p) = -χ(p)`, `λ(2) = 0`. -/
def lamF (m : ℕ) : ℝ := m.factorization.prod fun p k => (-eta p) ^ k

theorem lamF_abs_le (m : ℕ) : |lamF m| ≤ 1 := by
  unfold lamF
  rw [Finsupp.prod, Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
  rw [abs_pow, abs_neg]
  refine pow_le_one₀ (abs_nonneg _) ?_
  rcases eta_isSign p with he | he | he <;> rw [he] <;> norm_num

theorem lamF_one : lamF 1 = 1 := by simp [lamF]

theorem lamF_two : lamF 2 = 0 := by
  rw [lamF, Nat.prime_two.factorization, Finsupp.prod_single_index (by simp), eta_two]
  norm_num

/-- `|λ(m) m^{-x}| ≤ m^{-x}`: the majorant `∑ m^{-4σ}` of §13.3. -/
theorem abs_lam_term_le (m : ℕ) (x : ℝ) : |lamF m * (m : ℝ) ^ x| ≤ (m : ℝ) ^ x := by
  rw [abs_mul, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
  exact mul_le_of_le_one_left (rpow_nonneg (Nat.cast_nonneg _) _) (lamF_abs_le m)

/-- `a(m⁴) = λ(m)` for `1 ≤ m`, `m⁴ < Y` (Lemma 13.2 (c) and (13.4): no prime factor of `m` is
in the block, so `c_p = 0` there). -/
theorem CoefHyp.a_fourth (h : CoefHyp Y c) {m : ℕ} (hm : 0 < m) (hmY : m ^ 4 < Y) :
    eulerCoeff (cTot Y c) (m ^ 4) = lamF m := by
  have hm4 : m ^ 4 ≠ 0 := by positivity
  unfold eulerCoeff lamF
  rw [if_neg hm4, Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization,
    Nat.primeFactors_pow _ (by norm_num)]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hpY : p ≤ Y :=
    (Nat.le_of_dvd hm hpm).trans ((Nat.le_self_pow (by norm_num) m).trans hmY.le)
  have hpb : p ∉ block Y := fun hb => h.not_dvd hb hm hmY hpm
  rw [h.cTot_small hpY, cPlant_out hpb, localCoeff_at_zero, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul, if_pos (dvd_mul_right 4 _),
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- `a(q m⁴) = c_q λ(m)` for `q ∈ 𝒫`, `1 ≤ m`, `q m⁴ < Y`. -/
theorem CoefHyp.a_qfourth (h : CoefHyp Y c) {q m : ℕ} (hq : q ∈ block Y) (hm : 0 < m)
    (hmY : q * m ^ 4 < Y) : eulerCoeff (cTot Y c) (q * m ^ 4) = cPlant Y q * lamF m := by
  have hqp := (h.blk q hq).1
  have hm4 : m ^ 4 < Y := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hqp.pos) hmY
  have hcop : q.Coprime (m ^ 4) :=
    (Nat.Coprime.pow_right 4 ((hqp.coprime_iff_not_dvd).2 (h.not_dvd hq hm hm4)))
  rw [eulerCoeff_mul _ hcop, h.a_fourth hm hm4,
    show q = q ^ 1 from (pow_one q).symm, eulerCoeff_prime_pow _ hqp, pow_one, localCoeff_one,
    h.cTot_small (h.blk q hq).2.2.2.le]

/-- The support of `a` below `Y`. -/
theorem CoefHyp.a_support (h : CoefHyp Y c) {n : ℕ} (hn0 : 0 < n) (hnY : n < Y)
    (ha : eulerCoeff (cTot Y c) n ≠ 0) :
    (∃ m, 0 < m ∧ m ^ 4 < Y ∧ n = m ^ 4) ∨
      (∃ q ∈ block Y, ∃ m, 0 < m ∧ q * m ^ 4 < Y ∧ n = q * m ^ 4) := by
  have hn : n ≠ 0 := hn0.ne'
  unfold eulerCoeff at ha
  rw [if_neg hn, Finsupp.prod] at ha
  have hprod := Finset.prod_ne_zero_iff.1 ha
  -- facts at primes dividing `n`
  have hsupp : ∀ p ∈ n.factorization.support, p.Prime ∧ p ∣ n ∧ p ≤ Y := by
    intro p hp
    rw [Nat.support_factorization] at hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp,
      (Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)).trans hnY.le⟩
  have key1 : ∀ p ∈ n.factorization.support, p ∉ block Y → 4 ∣ n.factorization p := by
    intro p hp hpb
    have := hprod p hp
    rw [h.cTot_small (hsupp p hp).2.2, cPlant_out hpb, localCoeff_at_zero] at this
    by_contra h4; exact this (if_neg h4)
  by_cases hex : ∃ q ∈ n.factorization.support, q ∈ block Y
  · obtain ⟨q, hqs, hqb⟩ := hex
    obtain ⟨hqp, hqd, -⟩ := hsupp q hqs
    right
    have hqn : n = q * (n / q) := (Nat.mul_div_cancel' hqd).symm
    have hn' : n / q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hqn; exact hn hqn
    have hfac : ∀ p, (n / q).factorization p = n.factorization p - (if p = q then 1 else 0) := by
      intro p
      rw [Nat.factorization_div hqd, Finsupp.tsub_apply, hqp.factorization,
        Finsupp.single_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · simp [hpq, Ne.symm hpq]
    have hk : n.factorization q = 1 := by
      have h1 : 1 ≤ n.factorization q := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hqs)
      by_contra h2
      have h3 : q ^ 2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn).2 (by omega)
      have := Nat.le_of_dvd hn0 h3
      have := h.sq_gt hqb
      omega
    have h4 : ∀ p, 4 ∣ (n / q).factorization p := by
      intro p
      rw [hfac p]
      by_cases hpq : p = q
      · subst hpq; rw [if_pos rfl, hk]; simp
      · rw [if_neg hpq, Nat.sub_zero]
        by_cases hps : p ∈ n.factorization.support
        · refine key1 p hps fun hpb => ?_
          obtain ⟨hpp, hpd, -⟩ := hsupp p hps
          have hpqd : p * q ∣ n :=
            Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hpp hqp).2 hpq) hpd hqd
          have := Nat.le_of_dvd hn0 hpqd
          have := h.mul_gt hpb hqb
          omega
        · rw [Finsupp.notMem_support_iff.1 hps]; simp
    obtain ⟨m, hm⟩ := exists_fourth hn' h4
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact absurd (by rw [hm, h0]; norm_num) hn'
      · exact h0
    refine ⟨q, hqb, m, hm0, ?_, ?_⟩
    · rw [← hm, ← hqn]; exact hnY
    · rw [← hm]; exact hqn
  · push_neg at hex
    left
    have h4 : ∀ p, 4 ∣ n.factorization p := by
      intro p
      by_cases hps : p ∈ n.factorization.support
      · exact key1 p hps (hex p hps)
      · rw [Finsupp.notMem_support_iff.1 hps]; simp
    obtain ⟨m, hm⟩ := exists_fourth hn h4
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact absurd (by rw [hm, h0]; norm_num) hn
      · exact h0
    exact ⟨m, hm0, hm ▸ hnY, hm⟩

/-! ### The short sum -/

/-- `{m ∈ [1, Y] : q m⁴ < Y}`. -/
def Mset (Y q : ℕ) : Finset ℕ := (Finset.Icc 1 Y).filter fun m => q * m ^ 4 < Y

/-- `Z_q(σ) = ∑_{m ≥ 1, q m⁴ < Y} λ(m) m^{-4σ}`, a truncation of `Z(4σ)` (13.5). -/
def Zq (Y q : ℕ) (σ : ℝ) : ℝ := ∑ m ∈ Mset Y q, lamF m * (m : ℝ) ^ (-(4 * σ))

theorem cast_fourth_rpow (m : ℕ) (σ : ℝ) :
    ((m ^ 4 : ℕ) : ℝ) ^ (-σ) = (m : ℝ) ^ (-(4 * σ)) := by
  rw [Nat.cast_pow, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
  congr 1; push_cast; ring

/-- (10.11) before completing the sums: the exact form of `S(σ)`. -/
theorem CoefHyp.Ssum_eq (h : CoefHyp Y c) (σ : ℝ) :
    Ssum Y (zIn Y c) σ = Zq Y 1 σ + ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ) * Zq Y q σ := by
  set a := eulerCoeff (cTot Y c) with ha
  set term : ℕ → ℝ := fun n => zIn Y c n * (n : ℝ) ^ (-σ) with hterm
  set A := (Mset Y 1).image fun m => m ^ 4
  set Bs := ((block Y) ×ˢ (Finset.Icc 1 Y)).filter fun x => x.1 * x.2 ^ 4 < Y
  set B := Bs.image fun x => x.1 * x.2 ^ 4
  have hz : ∀ n, n < Y → zIn Y c n = a n := fun n hn => by
    simp [zIn, h.c_small hn.le, ha]
  have hAr : A ⊆ Finset.range Y := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have := (Finset.mem_filter.1 hm).2
    rw [Finset.mem_range]; omega
  have hBr : B ⊆ Finset.range Y := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (Finset.mem_filter.1 hx).2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro n hA hB
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hB
    obtain ⟨hxp, hxY⟩ := Finset.mem_filter.1 hx
    obtain ⟨hq, hm⟩ := Finset.mem_product.1 hxp
    obtain ⟨hm'1, hm'Y⟩ := Finset.mem_filter.1 hm'
    have hm'0 : 0 < m' := (Finset.mem_Icc.1 hm'1).1
    have hqd : x.1 ∣ m' ^ 4 := ⟨x.2 ^ 4, hxe.symm⟩
    exact h.not_dvd hq hm'0 (by omega) ((h.blk _ hq).1.dvd_of_dvd_pow hqd)
  have hzero : ∀ n ∈ Finset.range Y, n ∉ A ∪ B → term n = 0 := by
    intro n hn hnAB
    have hnY := Finset.mem_range.1 hn
    simp only [hterm]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp [zIn, eulerCoeff_zero, h.c_small (Nat.zero_le Y)]
    · rw [hz n hnY]
      by_cases han : a n = 0
      · rw [han, zero_mul]
      · exfalso
        rcases h.a_support h0 hnY han with ⟨m, hm0, hmY, rfl⟩ | ⟨q, hq, m, hm0, hmY, rfl⟩
        · refine hnAB (Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, ?_, rfl⟩))
          refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hm0, ?_⟩, by omega⟩
          have : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m
          omega
        · refine hnAB (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(q, m), ?_, rfl⟩))
          refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, Finset.mem_Icc.2 ⟨hm0, ?_⟩⟩, hmY⟩
          have : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m
          have : m ^ 4 ≤ q * m ^ 4 := Nat.le_mul_of_pos_left _ (h.blk q hq).1.pos
          omega
  have hsplit : Ssum Y (zIn Y c) σ = (∑ n ∈ A, term n) + ∑ n ∈ B, term n := by
    rw [← Finset.sum_union hdisj, Ssum]
    exact (Finset.sum_subset (Finset.union_subset hAr hBr) hzero).symm
  have hAval : ∑ n ∈ A, term n = Zq Y 1 σ := by
    rw [Finset.sum_image (fun x _ y _ hxy => Nat.pow_left_injective (by norm_num) hxy), Zq]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hmY⟩ := Finset.mem_filter.1 hm
    have hm0 : 0 < m := (Finset.mem_Icc.1 hm1).1
    simp only [hterm]
    rw [hz _ (by omega), ha, h.a_fourth hm0 (by omega), cast_fourth_rpow]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2 ^ 4) Bs := by
    intro x hx y hy hxy
    obtain ⟨hx1, hxY⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
    obtain ⟨hy1, hyY⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    obtain ⟨hxq, hxm⟩ := Finset.mem_product.1 hx1
    obtain ⟨hyq, hym⟩ := Finset.mem_product.1 hy1
    simp only at hxy
    have hxp := (h.blk _ hxq).1
    have hyp := (h.blk _ hyq).1
    have hym0 : 0 < y.2 := (Finset.mem_Icc.1 hym).1
    have hq : x.1 = y.1 := by
      by_contra hne
      have hd : x.1 ∣ y.1 * y.2 ^ 4 := ⟨x.2 ^ 4, hxy.symm⟩
      have hd2 : x.1 ∣ y.2 ^ 4 :=
        (Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hxp hyp).2 hne) hd)
      have hy4 : y.2 ^ 4 < Y := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hyp.pos) hyY
      exact h.not_dvd hxq hym0 hy4 (hxp.dvd_of_dvd_pow hd2)
    have hm : x.2 ^ 4 = y.2 ^ 4 := by
      rw [hq] at hxy; exact Nat.eq_of_mul_eq_mul_left hyp.pos hxy
    exact Prod.ext hq (Nat.pow_left_injective (by norm_num) hm)
  have hBval : ∑ n ∈ B, term n = ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ) * Zq Y q σ := by
    rw [Finset.sum_image hinj, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Zq, Mset, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := (Finset.mem_Icc.1 hm).1
    split_ifs with hmY
    · simp only [hterm]
      rw [hz _ hmY, ha, h.a_qfourth hq hm0 hmY, Nat.cast_mul,
        mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), cast_fourth_rpow]
      ring
    · simp
  rw [hsplit, hAval, hBval]

/-! ### Bounds for `Z_q` and for the block sums -/

theorem Mset_mono {Y q : ℕ} (hq : 1 ≤ q) : Mset Y q ⊆ Mset Y 1 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
  refine Finset.mem_filter.2 ⟨h1, ?_⟩
  have : 1 * m ^ 4 ≤ q * m ^ 4 := Nat.mul_le_mul_right _ hq
  omega

/-- `Z₁(σ) ≥ 1 - ∑_{3 ≤ m ≤ Y} m^{-2} ≥ 1/3` for `σ ≥ 1/2` (`λ(1) = 1`, `λ(2) = 0`,
`|λ| ≤ 1`): the truncated `Z(4σ)` is bounded below, in place of `|1/Z(4s)| ≤ ζ(2)` of (13.7). -/
theorem third_le_Zq {Y : ℕ} (hY : 2 ≤ Y) {σ : ℝ} (hσ : 1 / 2 ≤ σ) : 1 / 3 ≤ Zq Y 1 σ := by
  have h1 : 1 ∈ Mset Y 1 := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by omega⟩
  have hφ : ∀ m ∈ Mset Y 1, ((if m = 1 then (1 : ℝ) else 0) -
      (if 2 < m then ((m : ℝ) ^ 2)⁻¹ else 0)) ≤ lamF m * (m : ℝ) ^ (-(4 * σ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1
    rcases (show m = 1 ∨ m = 2 ∨ 2 < m by omega) with rfl | rfl | h2
    · simp [lamF_one]
    · simp [lamF_two]
    · rw [if_neg (by omega), if_pos h2, zero_sub]
      have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have e1 : (m : ℝ) ^ (-(4 * σ)) ≤ ((m : ℝ) ^ 2)⁻¹ := by
        rw [← rpow_natCast, ← rpow_neg (by positivity)]
        exact rpow_le_rpow_of_exponent_le hmr (by push_cast; linarith)
      have e2 := (abs_le.1 (abs_lam_term_le m (-(4 * σ)))).1
      linarith
  have hsub : (Mset Y 1).filter (fun m => 2 < m) ⊆ Finset.Ioo 2 (Y + 1) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm1).1).2
    exact Finset.mem_Ioo.2 ⟨hm2, by omega⟩
  have htail : ∑ m ∈ (Mset Y 1).filter (fun m => 2 < m), ((m : ℝ) ^ 2)⁻¹ ≤ 2 / 3 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      ((sum_Ioo_inv_sq_le 2 (Y + 1)).trans (by norm_num))
  have hsum : ∑ m ∈ Mset Y 1, ((if m = 1 then (1 : ℝ) else 0) -
      (if 2 < m then ((m : ℝ) ^ 2)⁻¹ else 0)) =
      1 - ∑ m ∈ (Mset Y 1).filter (fun m => 2 < m), ((m : ℝ) ^ 2)⁻¹ := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (Mset Y 1) 1 (fun _ => (1 : ℝ)), if_pos h1,
      Finset.sum_filter]
  calc (1 / 3 : ℝ) ≤ 1 - ∑ m ∈ (Mset Y 1).filter (fun m => 2 < m), ((m : ℝ) ^ 2)⁻¹ := by
        linarith
    _ ≤ Zq Y 1 σ := by rw [← hsum]; exact Finset.sum_le_sum hφ

/-- `|Z_q(s)| ≤ ∑_m m^{-4s}` when `4s > 1`. -/
theorem abs_Zq_le_tsum {Y q : ℕ} {s : ℝ} (hs : 1 < 4 * s) :
    |Zq Y q s| ≤ ∑' m : ℕ, (m : ℝ) ^ (-(4 * s)) :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum fun m _ => abs_lam_term_le m _).trans <|
      Summable.sum_le_tsum _ (fun m _ => rpow_nonneg (Nat.cast_nonneg _) _)
        (summable_nat_rpow.2 (by linarith))

/-- `∑_m m^{-3/2}`. -/
def Z32 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(3 / 2 : ℝ))

theorem Z32_nonneg : 0 ≤ Z32 := tsum_nonneg fun _ => rpow_nonneg (Nat.cast_nonneg _) _

/-- (10.13), the tails (bounded by the majorant `∑ m^{-4σ}`, §13.3):
`|Z₁(σ) - Z_q(σ)| ≤ L^{-1/8} ∑ m^{-3/2}` when `L ≤ Y/q`, `σ ≥ 1/2`. -/
theorem Zq_diff {Y q : ℕ} (hq : 1 ≤ q) {σ L : ℝ} (hσ : 1 / 2 ≤ σ) (hL : 0 < L)
    (hLq : L * q ≤ Y) : |Zq Y 1 σ - Zq Y q σ| ≤ L ^ (-(1 / 8 : ℝ)) * Z32 := by
  rw [Zq, Zq, ← Finset.sum_sdiff (Mset_mono hq), add_sub_cancel_right]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun m _ => abs_lam_term_le m _).trans ?_)
  have hpt : ∀ m ∈ Mset Y 1 \ Mset Y q,
      (m : ℝ) ^ (-(4 * σ)) ≤ L ^ (-(1 / 8 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro m hm
    obtain ⟨hm1, hmq⟩ := Finset.mem_sdiff.1 hm
    have hm0 : 1 ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 hm1).1).1
    have hmY : Y ≤ q * m ^ 4 := by
      by_contra hc
      exact hmq (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hm1).1, by omega⟩)
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hm4 : L ≤ (m : ℝ) ^ 4 := by
      have h1 : (Y : ℝ) ≤ q * (m : ℝ) ^ 4 := by exact_mod_cast hmY
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
      nlinarith
    calc (m : ℝ) ^ (-(4 * σ)) ≤ (m : ℝ) ^ (-2 : ℝ) :=
          rpow_le_rpow_of_exponent_le hmr (by linarith)
      _ = (m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          rw [← rpow_add (by linarith)]; norm_num
      _ ≤ L ^ (-(1 / 8 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
          gcongr
          have : (m : ℝ) ^ (-(1 / 2 : ℝ)) = ((m : ℝ) ^ 4) ^ (-(1 / 8 : ℝ)) := by
            rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
          rw [this]
          exact rpow_le_rpow_of_nonpos hL hm4 (by norm_num)
  calc ∑ m ∈ Mset Y 1 \ Mset Y q, (m : ℝ) ^ (-(4 * σ))
      ≤ ∑ m ∈ Mset Y 1 \ Mset Y q, L ^ (-(1 / 8 : ℝ)) * (m : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = L ^ (-(1 / 8 : ℝ)) * ∑ m ∈ Mset Y 1 \ Mset Y q, (m : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ L ^ (-(1 / 8 : ℝ)) * Z32 := by
        gcongr
        exact Summable.sum_le_tsum _ (fun m _ => rpow_nonneg (Nat.cast_nonneg _) _)
          (summable_nat_rpow.2 (by norm_num))

theorem cPlant_block (q : ℕ) (hq : q ∈ block Y) :
    cPlant Y q = -(Pr Y ^ β) / ((block Y).card : ℝ) := by simp [cPlant, hq]

theorem cPlant_nonpos (h : CoefHyp Y c) (q : ℕ) : cPlant Y q ≤ 0 := by
  unfold cPlant
  split_ifs
  · have := h.Ppos
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (rpow_nonneg this.le _)) (Nat.cast_nonneg _)
  · exact le_rfl

theorem CoefHyp.sum_cPlant (h : CoefHyp Y c) : ∑ q ∈ block Y, cPlant Y q = -(Pr Y ^ β) := by
  rw [Finset.sum_congr rfl fun q hq => cPlant_block q hq, Finset.sum_const, nsmul_eq_mul]
  have : ((block Y).card : ℝ) ≠ 0 := by exact_mod_cast h.card.ne'
  field_simp

/-- `∑_q c_q q^{-σ} ≥ -P^β P^{-σ}` (`σ ≥ 0`). -/
theorem CoefHyp.sig_ge (h : CoefHyp Y c) {σ : ℝ} (hσ : 0 ≤ σ) :
    -(Pr Y ^ β * Pr Y ^ (-σ)) ≤ ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ) := by
  have hP := h.Ppos
  calc -(Pr Y ^ β * Pr Y ^ (-σ)) = ∑ q ∈ block Y, cPlant Y q * Pr Y ^ (-σ) := by
        rw [← Finset.sum_mul, h.sum_cPlant]; ring
    _ ≤ _ := Finset.sum_le_sum fun q hq => by
        have hq := (h.blk q hq).2.1
        exact mul_le_mul_of_nonpos_left (rpow_le_rpow_of_nonpos hP hq.le (by linarith))
          (cPlant_nonpos h q)

/-- `∑_q c_q q^{-σ} ≤ -P^β (2P)^{-σ}` (`σ ≥ 0`). -/
theorem CoefHyp.sig_le (h : CoefHyp Y c) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ) ≤ -(Pr Y ^ β * (2 * Pr Y) ^ (-σ)) := by
  have hP := h.Ppos
  calc ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ)
      ≤ ∑ q ∈ block Y, cPlant Y q * (2 * Pr Y) ^ (-σ) := Finset.sum_le_sum fun q hq => by
        have h1 := (h.blk q hq).2.1
        have h2 := (h.blk q hq).2.2.1
        exact mul_le_mul_of_nonpos_left
          (rpow_le_rpow_of_nonpos (hP.trans h1) h2 (by linarith)) (cPlant_nonpos h q)
    _ = _ := by rw [← Finset.sum_mul, h.sum_cPlant]; ring

/-- `∑_q |c_q| q^{-s} ≤ P^β P^{-s}` (`s ≥ 0`). -/
theorem CoefHyp.abs_sig_le (h : CoefHyp Y c) {s : ℝ} (hs : 0 ≤ s) :
    ∑ q ∈ block Y, |cPlant Y q| * (q : ℝ) ^ (-s) ≤ Pr Y ^ β * Pr Y ^ (-s) := by
  have hP := h.Ppos
  calc ∑ q ∈ block Y, |cPlant Y q| * (q : ℝ) ^ (-s)
      ≤ ∑ q ∈ block Y, |cPlant Y q| * Pr Y ^ (-s) := Finset.sum_le_sum fun q hq => by
        have hq := (h.blk q hq).2.1
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hP hq.le (by linarith))
          (abs_nonneg _)
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        rw [Finset.sum_congr rfl fun q _ => abs_of_nonpos (cPlant_nonpos h q), Finset.sum_neg_distrib,
          h.sum_cPlant, neg_neg]

/-! ### The three estimates for `S` -/

/-- Lower bound: `S(σ) ≥ Z₁ (1 + Σ) + Σ T` when `|Z₁ - Z_q| ≤ T` on the block. -/
theorem CoefHyp.S_ge (h : CoefHyp Y c) (σ T : ℝ)
    (hT : ∀ q ∈ block Y, |Zq Y 1 σ - Zq Y q σ| ≤ T) :
    Zq Y 1 σ * (1 + ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ)) +
      (∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ)) * T ≤ Ssum Y (zIn Y c) σ := by
  rw [h.Ssum_eq, mul_add, mul_one, Finset.mul_sum, Finset.sum_mul, add_assoc,
    ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun q hq => ?_)
  have h1 : cPlant Y q * (q : ℝ) ^ (-σ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (cPlant_nonpos h q) (rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨h2, h3⟩ := abs_le.1 (hT q hq)
  nlinarith

/-- Upper bound: `S(σ) ≤ Z₁ (1 + Σ) - Σ T` when `|Z₁ - Z_q| ≤ T` on the block. -/
theorem CoefHyp.S_le (h : CoefHyp Y c) (σ T : ℝ)
    (hT : ∀ q ∈ block Y, |Zq Y 1 σ - Zq Y q σ| ≤ T) :
    Ssum Y (zIn Y c) σ ≤ Zq Y 1 σ * (1 + ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ)) -
      (∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-σ)) * T := by
  rw [h.Ssum_eq, mul_add, mul_one, Finset.mul_sum, Finset.sum_mul, add_sub_assoc,
    ← Finset.sum_sub_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun q hq => ?_)
  have h1 : cPlant Y q * (q : ℝ) ^ (-σ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (cPlant_nonpos h q) (rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨h2, h3⟩ := abs_le.1 (hT q hq)
  nlinarith

/-- The reflected sum: `|S(s)| ≤ Z (1 + P^β P^{-s})` when `|Z_q(s)| ≤ Z` for all `q`. -/
theorem CoefHyp.S_abs (h : CoefHyp Y c) {s Z : ℝ} (hs : 0 ≤ s) (hZ : ∀ q, |Zq Y q s| ≤ Z) :
    |Ssum Y (zIn Y c) s| ≤ Z * (1 + Pr Y ^ β * Pr Y ^ (-s)) := by
  rw [h.Ssum_eq]
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hZ 1)
  calc |Zq Y 1 s + ∑ q ∈ block Y, cPlant Y q * (q : ℝ) ^ (-s) * Zq Y q s|
      ≤ |Zq Y 1 s| + ∑ q ∈ block Y, |cPlant Y q * (q : ℝ) ^ (-s) * Zq Y q s| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ Z + ∑ q ∈ block Y, |cPlant Y q| * (q : ℝ) ^ (-s) * Z := by
        gcongr with q hq
        · exact hZ 1
        · rw [abs_mul, abs_mul, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)]
          gcongr
          exact hZ q
    _ = Z * (1 + ∑ q ∈ block Y, |cPlant Y q| * (q : ℝ) ^ (-s)) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ Z * (1 + Pr Y ^ β * Pr Y ^ (-s)) := by
        gcongr
        exact h.abs_sig_le hs

end SF.Zeros
