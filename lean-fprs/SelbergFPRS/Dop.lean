import SelbergFPRS.Params
import SelbergFPRS.Primes

/-!
# The replacement measure `D_x` (§4.2): (4.4)–(4.10)

Module **Dop**. Uses only `short_interval` (Primes) and the definitions in `Params`.
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF

namespace DopAux

/-! ### Elementary facts about windows and means -/

theorem abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]

theorem mem_primesIn {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) {p : ℕ} (hp : p ∈ primesIn x h) :
    p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + h := by
  unfold primesIn at hp
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  exact ⟨h3, (Nat.floor_lt hx).mp h1, (Nat.le_floor_iff (by linarith)).mp h2⟩

theorem sum_ite_mem_of_subset {R S : Finset ℕ} (hS : S ⊆ R) (f : ℕ → ℝ)
    {inst : DecidablePred (· ∈ S)} :
    ∑ p ∈ R, (@ite ℝ (p ∈ S) (inst p) (f p) 0) = ∑ p ∈ S, f p :=
  (Finset.sum_subset hS (fun _ _ hp => if_neg hp)).symm.trans
    (Finset.sum_congr rfl fun _ hp => if_pos hp)

/-- The mean of a nonempty set lying in `(a, b]` lies in `(a, b]`. -/
theorem fmean_bounds {S : Finset ℕ} {a b : ℝ} (hne : S.Nonempty)
    (h : ∀ p ∈ S, a < (p : ℝ) ∧ (p : ℝ) ≤ b) : a < fmean S ∧ fmean S ≤ b := by
  have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr hne.card_pos
  unfold fmean
  constructor
  · rw [lt_div_iff₀ hc]
    calc a * S.card = ∑ _p ∈ S, a := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ < ∑ p ∈ S, (p : ℝ) := Finset.sum_lt_sum_of_nonempty hne fun p hp => (h p hp).1
  · rw [div_le_iff₀ hc]
    calc ∑ p ∈ S, (p : ℝ) ≤ ∑ _p ∈ S, b := Finset.sum_le_sum fun p hp => (h p hp).2
      _ = b * S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem win1_sub {x : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ hl x) :
    win1 x ⊆ Finset.range (⌊x + 101 * hl x⌋₊ + 1) := by
  intro p hp
  obtain ⟨_, _, h2⟩ := mem_primesIn hx hh hp
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.le_floor (by linarith)

theorem win2_sub {x : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ hl x) :
    win2 x ⊆ Finset.range (⌊x + 101 * hl x⌋₊ + 1) := by
  intro p hp
  obtain ⟨_, _, h2⟩ := mem_primesIn (by positivity) hh hp
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.le_floor (by linarith)

/-- `D_x φ = (1+λ) U₁ φ - λ U₂ φ` for `x ≥ Y`, (4.4). -/
theorem Dapp_eq {Y : ℕ} {x : ℝ} (hxY : (Y : ℝ) ≤ x) (hx : 0 ≤ x) (hh : 0 ≤ hl x)
    (φ : ℕ → ℝ) :
    Dapp Y x φ = (1 + lam x) / ((win1 x).card : ℝ) * ∑ p ∈ win1 x, φ p -
      lam x / ((win2 x).card : ℝ) * ∑ p ∈ win2 x, φ p := by
  unfold Dapp
  simp only [Dw, not_lt.mpr hxY, if_false, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  rw [sum_ite_mem_of_subset (win1_sub hx hh), sum_ite_mem_of_subset (win2_sub hx hh),
    Finset.mul_sum, Finset.mul_sum]

/-- The conclusions (4.4)–(4.6) of `Dw_props`, given the two window counts. -/
theorem core {Y : ℕ} {x : ℝ} (hxY : (Y : ℝ) ≤ x) (hx1 : 1 < x)
    (hc1 : 99 / 100 * hl x / Real.log x ≤ ((win1 x).card : ℝ))
    (hc2 : 99 / 100 * hl x / Real.log x ≤ ((win2 x).card : ℝ)) :
    (∀ p : ℕ, Dw Y x p ≠ 0 → p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 101 * hl x) ∧
    Dapp Y x (fun _ => 1) = 1 ∧
    Dapp Y x (fun p => (p : ℝ)) = x ∧
    ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p| ≤ 101 / 99 ∧
    (∀ p : ℕ, |Dw Y x p| ≤ 100 / 99 * Real.log x / (99 / 100 * hl x)) ∧
    (∀ p : ℕ, x + hl x < p → |Dw Y x p| ≤ 1 / 99 * Real.log x / (99 / 100 * hl x)) := by
  have hx0 : 0 < x := by linarith
  have hh : 0 < hl x := Real.rpow_pos_of_pos hx0 _
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hc : 0 < 99 / 100 * hl x / Real.log x := by positivity
  have hn1 : 0 < ((win1 x).card : ℝ) := hc.trans_le hc1
  have hn2 : 0 < ((win2 x).card : ℝ) := hc.trans_le hc2
  have hn1' : ((win1 x).card : ℝ) ≠ 0 := hn1.ne'
  have hn2' : ((win2 x).card : ℝ) ≠ 0 := hn2.ne'
  have hne1 : (win1 x).Nonempty := Finset.card_pos.mp (by exact_mod_cast hn1)
  have hne2 : (win2 x).Nonempty := Finset.card_pos.mp (by exact_mod_cast hn2)
  have hm1 : ∀ p ∈ win1 x, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + hl x :=
    fun p hp => mem_primesIn hx0.le hh.le hp
  have hm2 : ∀ p ∈ win2 x, p.Prime ∧ x + 100 * hl x < p ∧ (p : ℝ) ≤ x + 100 * hl x + hl x :=
    fun p hp => mem_primesIn (by positivity) hh.le hp
  have hdisj : ∀ p, p ∈ win1 x → p ∉ win2 x := fun p h1 h2 => by
    have := (hm1 p h1).2.2; have := (hm2 p h2).2.1; linarith
  obtain ⟨hb1l, hb1u⟩ := fmean_bounds hne1 (fun p hp => ⟨(hm1 p hp).2.1, (hm1 p hp).2.2⟩)
  obtain ⟨hb2l, hb2u⟩ := fmean_bounds hne2 (fun p hp => ⟨(hm2 p hp).2.1, (hm2 p hp).2.2⟩)
  have hgap : 99 * hl x < fmean (win2 x) - fmean (win1 x) := by linarith
  have hgap0 : 0 < fmean (win2 x) - fmean (win1 x) := by linarith
  have hlam_def : lam x = (fmean (win1 x) - x) / (fmean (win2 x) - fmean (win1 x)) := rfl
  have hl0 : 0 ≤ lam x := by rw [hlam_def]; exact div_nonneg (by linarith) hgap0.le
  have hl1 : lam x ≤ 1 / 99 := by rw [hlam_def, div_le_iff₀ hgap0]; linarith
  have hleq : lam x * (fmean (win2 x) - fmean (win1 x)) = fmean (win1 x) - x := by
    rw [hlam_def]; exact div_mul_cancel₀ _ hgap0.ne'
  have hDw : ∀ p, Dw Y x p = (if p ∈ win1 x then (1 + lam x) / ((win1 x).card : ℝ) else 0) -
      (if p ∈ win2 x then lam x / ((win2 x).card : ℝ) else 0) := fun p => by
    unfold Dw; rw [if_neg (not_lt.mpr hxY)]
  have hq : 0 ≤ Real.log x / (99 / 100 * hl x) := by positivity
  have hinv : ∀ n : ℝ, 99 / 100 * hl x / Real.log x ≤ n → 1 / n ≤ Real.log x / (99 / 100 * hl x) := by
    intro n hn
    have hn0 : 0 < n := hc.trans_le hn
    rw [div_le_div_iff₀ hn0 (by positivity)]
    rw [div_le_iff₀ hlog] at hn
    linarith
  -- the second window alone
  have hsecond : ∀ p, p ∉ win1 x → |Dw Y x p| ≤ 1 / 99 * (Real.log x / (99 / 100 * hl x)) := by
    intro p h1
    rw [hDw, if_neg h1, zero_sub, abs_neg]
    by_cases h2 : p ∈ win2 x
    · rw [if_pos h2, abs_of_nonneg (div_nonneg hl0 hn2.le)]
      calc lam x / ((win2 x).card : ℝ) = lam x * (1 / ((win2 x).card : ℝ)) := by ring
        _ ≤ 1 / 99 * (Real.log x / (99 / 100 * hl x)) :=
          mul_le_mul hl1 (hinv _ hc2) (by positivity) (by norm_num)
    · rw [if_neg h2, abs_zero]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- support
    intro p hp
    rw [hDw] at hp
    by_cases h1 : p ∈ win1 x
    · obtain ⟨a, b, c⟩ := hm1 p h1
      exact ⟨a, b, by linarith⟩
    · by_cases h2 : p ∈ win2 x
      · obtain ⟨a, b, c⟩ := hm2 p h2
        exact ⟨a, by linarith, by linarith⟩
      · rw [if_neg h1, if_neg h2, sub_zero] at hp
        exact absurd rfl hp
  · -- (4.5), total mass
    rw [Dapp_eq hxY hx0.le hh.le]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp
    ring
  · -- (4.5), first moment
    rw [Dapp_eq hxY hx0.le hh.le]
    have e : (1 + lam x) / ((win1 x).card : ℝ) * ∑ p ∈ win1 x, (p : ℝ) -
        lam x / ((win2 x).card : ℝ) * ∑ p ∈ win2 x, (p : ℝ) =
        (1 + lam x) * fmean (win1 x) - lam x * fmean (win2 x) := by
      unfold fmean; ring
    rw [e]
    linear_combination (-1 : ℝ) * hleq
  · -- (4.5), total variation
    have habs : ∀ p, |Dw Y x p| ≤ (if p ∈ win1 x then (1 + lam x) / ((win1 x).card : ℝ) else 0) +
        (if p ∈ win2 x then lam x / ((win2 x).card : ℝ) else 0) := by
      intro p
      rw [hDw]
      refine (abs_sub_le_add _ _).trans (add_le_add ?_ ?_)
      · split_ifs
        · exact (abs_of_nonneg (div_nonneg (by linarith) hn1.le)).le
        · simp
      · split_ifs
        · exact (abs_of_nonneg (div_nonneg hl0 hn2.le)).le
        · simp
    calc ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p|
        ≤ ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1),
            ((if p ∈ win1 x then (1 + lam x) / ((win1 x).card : ℝ) else 0) +
            (if p ∈ win2 x then lam x / ((win2 x).card : ℝ) else 0)) :=
          Finset.sum_le_sum fun p _ => habs p
      _ = ∑ _p ∈ win1 x, (1 + lam x) / ((win1 x).card : ℝ) +
          ∑ _p ∈ win2 x, lam x / ((win2 x).card : ℝ) := by
          rw [Finset.sum_add_distrib, sum_ite_mem_of_subset (win1_sub hx0.le hh.le),
            sum_ite_mem_of_subset (win2_sub hx0.le hh.le)]
      _ = 1 + 2 * lam x := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp
          ring
      _ ≤ 101 / 99 := by linarith
  · -- (4.6)
    intro p
    rw [mul_div_assoc]
    by_cases h1 : p ∈ win1 x
    · rw [hDw, if_pos h1, if_neg (hdisj p h1), sub_zero,
        abs_of_nonneg (div_nonneg (by linarith) hn1.le)]
      calc (1 + lam x) / ((win1 x).card : ℝ) = (1 + lam x) * (1 / ((win1 x).card : ℝ)) := by ring
        _ ≤ 100 / 99 * (Real.log x / (99 / 100 * hl x)) :=
          mul_le_mul (by linarith) (hinv _ hc1) (by positivity) (by norm_num)
    · exact (hsecond p h1).trans (by linarith)
  · -- (4.6), beyond the first window
    intro p hp
    rw [mul_div_assoc]
    refine hsecond p fun h1 => ?_
    have := (hm1 p h1).2.2
    linarith

/-! ### Taylor's theorem with a second-derivative bound -/

theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f f' hlt
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Set.Ioo_subset_Icc_self ht))
  have h0 := h c (Set.Ioo_subset_Icc_self hc)
  rw [hcd, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at h0
  linarith

/-- `|φ(a) + (t-a) φ'(a) - φ(t)| ≤ M (t-a)²/2` on `[a, b]`. -/
theorem taylor2 {φ φ' φ'' : ℝ → ℝ} {M a b : ℝ}
    (hd : ∀ u ∈ Set.Icc a b, HasDerivAt φ (φ' u) u ∧ HasDerivAt φ' (φ'' u) u ∧ |φ'' u| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    |φ a + (t - a) * φ' a - φ t| ≤ M * (t - a) ^ 2 / 2 := by
  obtain ⟨hat, htb⟩ := ht
  -- first derivative: `|φ'(s) - φ'(a)| ≤ M (s - a)`
  have hd1 : ∀ s ∈ Set.Icc a t, |φ' s - φ' a| ≤ M * (s - a) := by
    intro s hs
    have hsub : ∀ u ∈ Set.Icc a s, u ∈ Set.Icc a b :=
      fun u hu => ⟨hu.1, hu.2.trans (hs.2.trans htb)⟩
    have e1 := le_of_hasDerivAt_nonneg (f := fun u => M * (u - a) - (φ' u - φ' a))
      (f' := fun u => M - φ'' u) hs.1
      (fun u hu => by
        have h2 := (hd u (hsub u hu)).2.1
        exact ((((hasDerivAt_id' u).sub_const a).const_mul M).sub
          (h2.sub_const (φ' a))).congr_deriv (by ring))
      (fun u hu => by
        have := (hd u (hsub u hu)).2.2
        have := le_abs_self (φ'' u)
        show 0 ≤ M - φ'' u
        linarith)
    have e2 := le_of_hasDerivAt_nonneg (f := fun u => M * (u - a) + (φ' u - φ' a))
      (f' := fun u => M + φ'' u) hs.1
      (fun u hu => by
        have h2 := (hd u (hsub u hu)).2.1
        exact ((((hasDerivAt_id' u).sub_const a).const_mul M).add
          (h2.sub_const (φ' a))).congr_deriv (by ring))
      (fun u hu => by
        have := (hd u (hsub u hu)).2.2
        have := neg_abs_le (φ'' u)
        show 0 ≤ M + φ'' u
        linarith)
    have e1' : M * (a - a) - (φ' a - φ' a) ≤ M * (s - a) - (φ' s - φ' a) := e1
    have e2' : M * (a - a) + (φ' a - φ' a) ≤ M * (s - a) + (φ' s - φ' a) := e2
    rw [abs_le]
    constructor <;> linarith
  have hsub : ∀ u ∈ Set.Icc a t, u ∈ Set.Icc a b := fun u hu => ⟨hu.1, hu.2.trans htb⟩
  have hsq : ∀ u : ℝ, HasDerivAt (fun u => M * ((u - a) * (u - a)) / 2)
      (M * (1 * (u - a) + (u - a) * 1) / 2) u := fun u =>
    ((((hasDerivAt_id' u).sub_const a).mul ((hasDerivAt_id' u).sub_const a)).const_mul M).div_const 2
  have hE : ∀ u ∈ Set.Icc a t, HasDerivAt (fun u => φ u - φ a - (u - a) * φ' a)
      (φ' u - 1 * φ' a) u := fun u hu =>
    (((hd u (hsub u hu)).1.sub_const (φ a)).sub (((hasDerivAt_id' u).sub_const a).mul_const (φ' a)))
  have g1 := le_of_hasDerivAt_nonneg
    (f := fun u => M * ((u - a) * (u - a)) / 2 - (φ u - φ a - (u - a) * φ' a))
    (f' := fun u => M * (u - a) - (φ' u - φ' a)) hat
    (fun u hu => ((hsq u).sub (hE u hu)).congr_deriv (by ring))
    (fun u hu => by
      have := (abs_le.mp (hd1 u hu)).2
      show 0 ≤ M * (u - a) - (φ' u - φ' a)
      linarith)
  have g2 := le_of_hasDerivAt_nonneg
    (f := fun u => M * ((u - a) * (u - a)) / 2 + (φ u - φ a - (u - a) * φ' a))
    (f' := fun u => M * (u - a) + (φ' u - φ' a)) hat
    (fun u hu => ((hsq u).add (hE u hu)).congr_deriv (by ring))
    (fun u hu => by
      have := (abs_le.mp (hd1 u hu)).1
      show 0 ≤ M * (u - a) + (φ' u - φ' a)
      linarith)
  have g1' : M * ((a - a) * (a - a)) / 2 - (φ a - φ a - (a - a) * φ' a) ≤
      M * ((t - a) * (t - a)) / 2 - (φ t - φ a - (t - a) * φ' a) := g1
  have g2' : M * ((a - a) * (a - a)) / 2 + (φ a - φ a - (a - a) * φ' a) ≤
      M * ((t - a) * (t - a)) / 2 + (φ t - φ a - (t - a) * φ' a) := g2
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Measurability -/

/-- Anything computed from the primes in `(a(x), a(x) + b(x)]` is measurable in `x`: it is a
function of `(⌊a(x)⌋₊, ⌊a(x) + b(x)⌋₊) ∈ ℕ × ℕ`. -/
theorem measurable_primesIn_comp {β : Type*} [MeasurableSpace β] (G : Finset ℕ → β)
    {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => G (primesIn (a x) (b x)) := by
  have hF : Measurable fun k : ℕ × ℕ => G ((Finset.Ioc k.1 k.2).filter Nat.Prime) :=
    measurable_of_countable _
  exact hF.comp (ha.nat_floor.prodMk (ha.add hb).nat_floor)

theorem ordinary_measurable' : MeasurableSet {x : ℝ | ordinary x} := by
  have hc : Measurable fun x : ℝ => 99 / 100 * x ^ θ₁ / Real.log x :=
    (measurable_const.mul (measurable_id.pow_const _)).div Real.measurable_log
  have h1 : Measurable fun x : ℝ => (primeCountIn x (x ^ θ₁) : ℝ) :=
    measurable_primesIn_comp (fun S => (S.card : ℝ)) measurable_id (measurable_id.pow_const _)
  have h2 : Measurable fun x : ℝ => (primeCountIn (x + 100 * x ^ θ₁) (x ^ θ₁) : ℝ) :=
    measurable_primesIn_comp (fun S => (S.card : ℝ))
      (measurable_id.add (measurable_const.mul (measurable_id.pow_const _)))
      (measurable_id.pow_const _)
  exact (measurableSet_le hc h1).inter (measurableSet_le hc h2)

theorem thE_measurable : Measurable thE := by
  unfold thE
  exact Measurable.ite ordinary_measurable' measurable_const measurable_const

theorem hl_measurable : Measurable hl := by
  unfold hl
  exact measurable_id.pow thE_measurable

theorem win1_comp {β : Type*} [MeasurableSpace β] (G : Finset ℕ → β) :
    Measurable fun x => G (win1 x) :=
  measurable_primesIn_comp G measurable_id hl_measurable

theorem win2_comp {β : Type*} [MeasurableSpace β] (G : Finset ℕ → β) :
    Measurable fun x => G (win2 x) :=
  measurable_primesIn_comp G (measurable_id.add (measurable_const.mul hl_measurable)) hl_measurable

theorem lam_measurable : Measurable lam := by
  unfold lam
  exact ((win1_comp fmean).sub measurable_id).div ((win2_comp fmean).sub (win1_comp fmean))

theorem Dw_measurable' (Y p : ℕ) : Measurable fun x : ℝ => Dw Y x p := by
  unfold Dw
  have hS1 : MeasurableSet {x : ℝ | p ∈ win1 x} :=
    measurableSet_setOfPred.mpr (win1_comp fun S => p ∈ S)
  have hS2 : MeasurableSet {x : ℝ | p ∈ win2 x} :=
    measurableSet_setOfPred.mpr (win2_comp fun S => p ∈ S)
  have hA : Measurable fun x : ℝ => (1 + lam x) / ((win1 x).card : ℝ) :=
    (measurable_const.add lam_measurable).div (win1_comp fun S => (S.card : ℝ))
  have hB : Measurable fun x : ℝ => lam x / ((win2 x).card : ℝ) :=
    lam_measurable.div (win2_comp fun S => (S.card : ℝ))
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact (Measurable.ite hS1 hA measurable_const).sub (Measurable.ite hS2 hB measurable_const)

end DopAux

open DopAux

/-- (4.4)–(4.6) and the elementary facts about `h = x^{θ(x)}`, for `x ≥ Y`, `Y` large. -/
theorem Dw_props : ∀ᶠ Y : ℕ in atTop, ∀ x : ℝ, (Y : ℝ) ≤ x →
    x ^ θ₁ ≤ hl x ∧ hl x ≤ x ^ θ₂ ∧ 101 * hl x ≤ x ∧
    (∀ p : ℕ, Dw Y x p ≠ 0 → p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + 101 * hl x) ∧
    Dapp Y x (fun _ => 1) = 1 ∧
    Dapp Y x (fun p => (p : ℝ)) = x ∧
    ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p| ≤ 101 / 99 ∧
    (∀ p : ℕ, |Dw Y x p| ≤ 100 / 99 * Real.log x / (99 / 100 * hl x)) ∧
    (∀ p : ℕ, x + hl x < p → |Dw Y x p| ≤ 1 / 99 * Real.log x / (99 / 100 * hl x)) := by
  -- (2.1) with `ε = 1/200`
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (short_interval (1 / 200) (by norm_num))
  have hQ : ∀ᶠ x : ℝ in atTop, 1 < x ∧ 101 * x ^ θ₂ ≤ x ∧ 198 * Real.log 2 ≤ Real.log x := by
    refine (eventually_gt_atTop 1).and (Filter.Eventually.and ?_ ?_)
    · filter_upwards [eventually_gt_atTop 0,
        (tendsto_rpow_atTop (by norm_num [θ₂] : (0 : ℝ) < 1 - θ₂)).eventually_ge_atTop 101]
        with x hx0 hx
      have hp : 0 ≤ x ^ θ₂ := Real.rpow_nonneg hx0.le _
      calc 101 * x ^ θ₂ ≤ x ^ (1 - θ₂) * x ^ θ₂ := mul_le_mul_of_nonneg_right hx hp
        _ = x := by rw [← Real.rpow_add hx0]; simp
    · exact Real.tendsto_log_atTop.eventually_ge_atTop _
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hQ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max U X)] with Y hY x hxY
  have hxU : U ≤ x := (le_max_left _ _).trans (hY.trans hxY)
  have hxX : X ≤ x := (le_max_right _ _).trans (hY.trans hxY)
  obtain ⟨hx1, h101', hlog2⟩ := hX x hxX
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hp2 : 0 < x ^ θ₂ := Real.rpow_pos_of_pos hx0 _
  have hθ : x ^ θ₁ ≤ x ^ θ₂ := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num [θ₁, θ₂])
  by_cases ho : ordinary x
  · -- ordinary: `h = x^{θ₁}`, the counts hold by definition
    have he : hl x = x ^ θ₁ := by unfold hl thE; rw [if_pos ho]
    have hc1 : 99 / 100 * hl x / Real.log x ≤ ((win1 x).card : ℝ) := by
      unfold win1; rw [he]; exact ho.1
    have hc2 : 99 / 100 * hl x / Real.log x ≤ ((win2 x).card : ℝ) := by
      unfold win2; rw [he]; exact ho.2
    refine ⟨he.ge, he ▸ hθ, ?_, core hxY hx1 hc1 hc2⟩
    rw [he]; linarith
  · -- exceptional: `h = x^{θ₂}`, the counts come from (2.1)
    have he : hl x = x ^ θ₂ := by unfold hl thE; rw [if_neg ho]
    have hHx : x ^ θ₂ ≤ x := by linarith
    have hc1 : 99 / 100 * hl x / Real.log x ≤ ((win1 x).card : ℝ) := by
      unfold win1; rw [he]
      have := hU x hxU (x ^ θ₂) (by linarith) hHx
      refine le_trans ?_ this
      rw [div_le_div_iff_of_pos_right hlog]
      linarith
    have hc2 : 99 / 100 * hl x / Real.log x ≤ ((win2 x).card : ℝ) := by
      unfold win2; rw [he]
      set u := x + 100 * x ^ θ₂ with hu_def
      have hu2 : u ≤ 2 * x := by linarith
      have hu1 : 1 < u := by linarith
      have hH1 : 1 / 2 * u ^ θ₂ ≤ x ^ θ₂ := by
        have h2θ : (2 : ℝ) ^ θ₂ ≤ 2 := by
          calc (2 : ℝ) ^ θ₂ ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [θ₂])
            _ = 2 := Real.rpow_one 2
        have : u ^ θ₂ ≤ 2 * x ^ θ₂ :=
          calc u ^ θ₂ ≤ (2 * x) ^ θ₂ :=
                Real.rpow_le_rpow (by linarith) hu2 (by norm_num [θ₂])
            _ = 2 ^ θ₂ * x ^ θ₂ := Real.mul_rpow (by norm_num) hx0.le
            _ ≤ 2 * x ^ θ₂ := mul_le_mul_of_nonneg_right h2θ hp2.le
        linarith
      have := hU u (by linarith) (x ^ θ₂) hH1 (by linarith)
      refine le_trans ?_ this
      have hlogu : 0 < Real.log u := Real.log_pos hu1
      have hlu : Real.log u ≤ Real.log 2 + Real.log x := by
        rw [← Real.log_mul (by norm_num) hx0.ne']
        exact Real.log_le_log (by linarith) hu2
      rw [div_le_div_iff₀ hlog hlogu]
      have h3 := mul_le_mul_of_nonneg_left hlu hp2.le
      have h4 := mul_le_mul_of_nonneg_left hlog2 hp2.le
      nlinarith
    refine ⟨he ▸ hθ, he.le, ?_, core hxY hx1 hc1 hc2⟩
    rw [he]; exact h101'

/-- (4.8): Taylor's theorem with the two moment conditions. -/
theorem taylor_D : ∀ᶠ Y : ℕ in atTop, ∀ x : ℝ, (Y : ℝ) ≤ x →
    ∀ (φ φ' φ'' : ℝ → ℝ) (M : ℝ),
      (∀ u ∈ Set.Icc x (x + 101 * hl x),
        HasDerivAt φ (φ' u) u ∧ HasDerivAt φ' (φ'' u) u ∧ |φ'' u| ≤ M) →
      |φ x - Dapp Y x (fun p => φ p)| ≤ 1 / 2 * (101 * hl x) ^ 2 * (101 / 99) * M := by
  filter_upwards [Dw_props] with Y hY x hx φ φ' φ'' M hd
  obtain ⟨-, -, h101, hsupp, h1, hid, hvar, -, -⟩ := hY x hx
  have hx0 : 0 ≤ x := (Nat.cast_nonneg Y).trans hx
  have hh : 0 ≤ hl x := Real.rpow_nonneg hx0 _
  have hM : 0 ≤ M := (abs_nonneg _).trans (hd x ⟨le_rfl, by linarith⟩).2.2
  have key : φ x - Dapp Y x (fun p => φ p) = ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1),
      Dw Y x p * (φ x + ((p : ℝ) - x) * φ' x - φ p) := by
    have e : ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1),
        Dw Y x p * (φ x + ((p : ℝ) - x) * φ' x - φ p) =
        (φ x - x * φ' x) * Dapp Y x (fun _ => 1) + φ' x * Dapp Y x (fun p => (p : ℝ)) -
          Dapp Y x (fun p => φ p) := by
      simp only [Dapp]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [e, h1, hid]
    ring
  rw [key]
  have hC : 0 ≤ 1 / 2 * (101 * hl x) ^ 2 * M := by positivity
  calc |∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), Dw Y x p * (φ x + ((p : ℝ) - x) * φ' x - φ p)|
      ≤ ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1),
          |Dw Y x p * (φ x + ((p : ℝ) - x) * φ' x - φ p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1),
          |Dw Y x p| * (1 / 2 * (101 * hl x) ^ 2 * M) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul]
        by_cases hp : Dw Y x p = 0
        · simp [hp]
        obtain ⟨-, hxp, hpx⟩ := hsupp p hp
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have ht := taylor2 hd ⟨hxp.le, hpx⟩
        have hsq : ((p : ℝ) - x) ^ 2 ≤ (101 * hl x) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have := mul_le_mul_of_nonneg_left hsq hM
        linarith
    _ = (∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), |Dw Y x p|) *
          (1 / 2 * (101 * hl x) ^ 2 * M) := (Finset.sum_mul _ _ _).symm
    _ ≤ 101 / 99 * (1 / 2 * (101 * hl x) ^ 2 * M) := mul_le_mul_of_nonneg_right hvar hC
    _ = 1 / 2 * (101 * hl x) ^ 2 * (101 / 99) * M := by ring

/-- Measurability of the weights in `x` (needed to apply `D` to densities). -/
theorem Dw_measurable (Y p : ℕ) : Measurable fun x : ℝ => Dw Y x p :=
  Dw_measurable' Y p

theorem ordinary_measurable : MeasurableSet {x : ℝ | ordinary x} :=
  ordinary_measurable'

/-- (4.7) for atoms: `‖Dz‖ ≤ (101/99) ∑_{n ≥ Y} |z_n| n^{-κ}`. -/
theorem Dseq_bound : ∀ᶠ Y : ℕ in atTop, ∀ z : ℕ → ℝ, WSummable z →
    WSummable (Dseq Y z) ∧
    wnorm (Dseq Y z) ≤ 101 / 99 * ∑' n : ℕ, (if (Y : ℝ) ≤ n then |z n| * (n : ℝ) ^ (-κ) else 0) := by
  filter_upwards [Dw_props, eventually_ge_atTop 1] with Y hY hY1 z hz
  have hY1' : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  -- every prime used exceeds the starting point, which is `≥ Y`
  have hsupp : ∀ n p : ℕ, Dw Y n p ≠ 0 → (Y : ℝ) ≤ n ∧ (n : ℝ) < p := by
    intro n p hp
    by_cases hn : (n : ℝ) < Y
    · exact absurd (by unfold Dw; rw [if_pos hn]) hp
    · have hn' : (Y : ℝ) ≤ n := not_lt.mp hn
      exact ⟨hn', ((hY n hn').2.2.2.1 p hp).2.1⟩
  -- the total variation bound over any finite set of primes
  have hvar : ∀ n : ℕ, (Y : ℝ) ≤ n → ∀ F : Finset ℕ, ∑ p ∈ F, |Dw Y n p| ≤ 101 / 99 := by
    intro n hn F
    obtain ⟨-, -, -, hs, -, -, hv, -, -⟩ := hY n hn
    calc ∑ p ∈ F, |Dw Y n p|
        ≤ ∑ p ∈ F ∪ Finset.range (⌊(n : ℝ) + 101 * hl n⌋₊ + 1), |Dw Y n p| :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun _ _ _ => abs_nonneg _)
      _ = ∑ p ∈ Finset.range (⌊(n : ℝ) + 101 * hl n⌋₊ + 1), |Dw Y n p| := by
          refine (Finset.sum_subset Finset.subset_union_right fun p _ hpR => ?_).symm
          by_contra hne
          have := hs p (fun h0 => hne (by rw [h0, abs_zero]))
          exact hpR (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor this.2.2)))
      _ ≤ 101 / 99 := hv
  set w : ℕ → ℝ := fun n => if (Y : ℝ) ≤ n then |z n| * (n : ℝ) ^ (-κ) else 0 with hw_def
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [hw_def]; split_ifs
    · positivity
    · exact le_rfl
  have hws : Summable w := Summable.of_nonneg_of_le hw0 (fun n => by
    simp only [hw_def]; split_ifs
    · exact le_rfl
    · positivity) hz
  -- the contribution of one starting point `n`
  have hn_bound : ∀ (n : ℕ) (F : Finset ℕ),
      ∑ p ∈ F, |z n| * |Dw Y n p| * (p : ℝ) ^ (-κ) ≤ 101 / 99 * w n := by
    intro n F
    by_cases hn : (Y : ℝ) ≤ n
    · have hn0 : (0 : ℝ) < n := by linarith
      calc ∑ p ∈ F, |z n| * |Dw Y n p| * (p : ℝ) ^ (-κ)
          ≤ ∑ p ∈ F, |z n| * (n : ℝ) ^ (-κ) * |Dw Y n p| := Finset.sum_le_sum fun p _ => by
            by_cases hp : Dw Y n p = 0
            · simp [hp]
            · have hnp := (hsupp n p hp).2
              have hk := Real.rpow_le_rpow_of_nonpos hn0 hnp.le (by norm_num [κ] : -κ ≤ 0)
              have h0 : 0 ≤ |z n| * |Dw Y n p| := by positivity
              calc |z n| * |Dw Y n p| * (p : ℝ) ^ (-κ)
                  ≤ |z n| * |Dw Y n p| * (n : ℝ) ^ (-κ) := mul_le_mul_of_nonneg_left hk h0
                _ = |z n| * (n : ℝ) ^ (-κ) * |Dw Y n p| := by ring
        _ = |z n| * (n : ℝ) ^ (-κ) * ∑ p ∈ F, |Dw Y n p| := (Finset.mul_sum _ _ _).symm
        _ ≤ |z n| * (n : ℝ) ^ (-κ) * (101 / 99) :=
            mul_le_mul_of_nonneg_left (hvar n hn F) (by positivity)
        _ = 101 / 99 * w n := by simp only [hw_def, if_pos hn]; ring
    · have h0 : ∀ p, Dw Y n p = 0 := fun p => by unfold Dw; rw [if_pos (not_le.mp hn)]
      have hw : w n = 0 := by simp only [hw_def, if_neg hn]
      simp [h0, hw]
  have hF : ∀ F : Finset ℕ, ∑ p ∈ F, |Dseq Y z p| * (p : ℝ) ^ (-κ) ≤ 101 / 99 * ∑' n, w n := by
    intro F
    have hpm : ∀ p ∈ F, Finset.range p ⊆ Finset.range (F.sup id + 1) := fun p hp =>
      fun n hn => Finset.mem_range.mpr (by
        have h1 := Finset.mem_range.mp hn
        have h2 := Finset.le_sup (f := id) hp
        simp only [id] at h2
        omega)
    calc ∑ p ∈ F, |Dseq Y z p| * (p : ℝ) ^ (-κ)
        ≤ ∑ p ∈ F, ∑ n ∈ Finset.range (F.sup id + 1), |z n| * |Dw Y n p| * (p : ℝ) ^ (-κ) :=
          Finset.sum_le_sum fun p hp => by
            calc |Dseq Y z p| * (p : ℝ) ^ (-κ)
                ≤ (∑ n ∈ Finset.range p, |z n| * |Dw Y n p|) * (p : ℝ) ^ (-κ) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  unfold Dseq
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                  exact Finset.sum_congr rfl fun n _ => abs_mul _ _
              _ = ∑ n ∈ Finset.range p, |z n| * |Dw Y n p| * (p : ℝ) ^ (-κ) :=
                  Finset.sum_mul _ _ _
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hpm p hp)
                  (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Finset.range (F.sup id + 1), ∑ p ∈ F, |z n| * |Dw Y n p| * (p : ℝ) ^ (-κ) :=
          Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range (F.sup id + 1), 101 / 99 * w n :=
          Finset.sum_le_sum fun n _ => hn_bound n F
      _ = 101 / 99 * ∑ n ∈ Finset.range (F.sup id + 1), w n := (Finset.mul_sum _ _ _).symm
      _ ≤ 101 / 99 * ∑' n, w n :=
          mul_le_mul_of_nonneg_left (hws.sum_le_tsum _ (fun n _ => hw0 n)) (by norm_num)
  have hnn : 0 ≤ fun p : ℕ => |Dseq Y z p| * (p : ℝ) ^ (-κ) := fun p => by positivity
  exact ⟨summable_of_sum_le hnn hF, Real.tsum_le_of_sum_le hnn hF⟩

end SF
