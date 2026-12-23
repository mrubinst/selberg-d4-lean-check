import SelbergFPRS.Params
import SelbergFPRS.Dop

/-!
# The pointwise bound (8.1) on `(Dz)({p})` in terms of interval sums

For a prime `p > Y`, the `n` with `D_n({p}) ≠ 0` and `θ(n) = θ` lie in the two intervals
`I_{θ,0}(p)`, `I_{θ,100}(p)` of (4.10). Each has diameter `< p^θ` and lies in `[p/2, p]`, so it is
contained in an interval `(X - p^θ, X]` with `p/2 ≤ X - p^θ`, `X ≤ p`. The weights (4.6) are
`≤ (100/99) log n / (0.99 n^θ)` on the first and `≤ (1/99) log n / (0.99 n^θ)` on the second, and
`log n / n^θ ≤ 1.001 log p / p^θ` there. This gives (8.1) with `1 + o(1)` replaced by `1.001`.
-/

noncomputable section
open Real Filter

namespace SF

lemma θ₁_pos : 0 < θ₁ := by norm_num [θ₁]
lemma θ₂_pos : 0 < θ₂ := by norm_num [θ₂]
lemma θ₁_le_one : θ₁ ≤ 1 := by norm_num [θ₁]
lemma θ₂_le_one : θ₂ ≤ 1 := by norm_num [θ₂]
lemma θ₁_le_θ₂ : θ₁ ≤ θ₂ := by norm_num [θ₁, θ₂]

lemma thE_cases (x : ℝ) : thE x = θ₁ ∨ thE x = θ₂ := by
  unfold thE; split_ifs <;> simp

lemma hl_eq (x : ℝ) : hl x = x ^ thE x := rfl

lemma win1_mem {n p : ℕ} (h : p ∈ win1 (n : ℝ)) : n < p ∧ (p : ℝ) ≤ n + hl n := by
  unfold win1 primesIn at h
  rw [Finset.mem_filter, Finset.mem_Ioc, Nat.floor_natCast] at h
  refine ⟨h.1.1, ?_⟩
  have h0 : (0 : ℝ) ≤ n + hl n :=
    add_nonneg (Nat.cast_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
  exact (Nat.le_floor_iff h0).1 h.1.2

lemma win2_mem {n p : ℕ} (h : p ∈ win2 (n : ℝ)) :
    (n : ℝ) + 100 * hl n < p ∧ (p : ℝ) ≤ n + 100 * hl n + hl n := by
  unfold win2 primesIn at h
  rw [Finset.mem_filter, Finset.mem_Ioc] at h
  have hh : 0 ≤ hl (n : ℝ) := rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨Nat.lt_of_floor_lt h.1.1, ?_⟩
  exact (Nat.le_floor_iff (by positivity)).1 h.1.2

lemma Dw_eq_zero_of_lt {Y n p : ℕ} (h : (n : ℝ) < Y) : Dw Y n p = 0 := by
  simp [Dw, h]

lemma Dw_eq_zero_of_not_mem {Y n p : ℕ} (h1 : p ∉ win1 (n : ℝ)) (h2 : p ∉ win2 (n : ℝ)) :
    Dw Y n p = 0 := by
  unfold Dw; simp [h1, h2]

/-- The weight factor `1.001 k log p / (0.99 p^θ)`. -/
def wt (p : ℕ) (θ k : ℝ) : ℝ := 1001 / 1000 * k * Real.log p / (99 / 100 * (p : ℝ) ^ θ)

/-- `log n / n^θ ≤ 1.001 log p / p^θ` for the contributing `n` (`p - 101 n^θ ≤ n < p`). -/
lemma weight_le {Y n p : ℕ} {θ k : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hY : 1 ≤ Y)
    (hn : (Y : ℝ) ≤ n) (hnp : n < p) (hp : 101101 * (p : ℝ) ^ θ ≤ p)
    (hpn : (p : ℝ) ≤ n + 101 * (n : ℝ) ^ θ) (hk : 0 ≤ k) :
    k * Real.log n / (99 / 100 * (n : ℝ) ^ θ) ≤ wt p θ k := by
  unfold wt
  have hn1 : (1 : ℝ) ≤ n := le_trans (by exact_mod_cast hY) hn
  have hnp' : (n : ℝ) ≤ p := by exact_mod_cast hnp.le
  have hn0 : (0 : ℝ) < n := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  have hθn : (n : ℝ) ^ θ ≤ (p : ℝ) ^ θ := rpow_le_rpow hn0.le hnp' hθ0.le
  have hnlow : 1000 / 1001 * (p : ℝ) ≤ n := by linarith
  have hpow : 1000 / 1001 * (p : ℝ) ^ θ ≤ (n : ℝ) ^ θ := by
    have h1 : ((1000 : ℝ) / 1001) ^ (1 : ℝ) ≤ ((1000 : ℝ) / 1001) ^ θ :=
      rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hθ1
    rw [rpow_one] at h1
    calc 1000 / 1001 * (p : ℝ) ^ θ ≤ ((1000 : ℝ) / 1001) ^ θ * (p : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_right h1 (rpow_nonneg hp0.le _)
      _ = (1000 / 1001 * (p : ℝ)) ^ θ := (mul_rpow (by norm_num) hp0.le).symm
      _ ≤ (n : ℝ) ^ θ := rpow_le_rpow (by positivity) hnlow hθ0.le
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlog : Real.log n ≤ Real.log p := Real.log_le_log hn0 hnp'
  have hpθ : 0 < (p : ℝ) ^ θ := rpow_pos_of_pos hp0 _
  have hnθ : 0 < (n : ℝ) ^ θ := rpow_pos_of_pos hn0 _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : k * Real.log n * (p : ℝ) ^ θ ≤ 1001 / 1000 * k * Real.log p * (n : ℝ) ^ θ := by
    calc k * Real.log n * (p : ℝ) ^ θ ≤ k * Real.log p * (p : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hk) hpθ.le
      _ = 1001 / 1000 * k * Real.log p * (1000 / 1001 * (p : ℝ) ^ θ) := by ring
      _ ≤ 1001 / 1000 * k * Real.log p * (n : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (mul_nonneg (by norm_num) hk) (hlogn.trans hlog))
  linarith

/-- An interval `I_{θ,j}(p)` (4.10) of contributing `n` has diameter `< p^θ` and lies in
`[p/2, p]`; so a bound for all intervals `(X - p^θ, X]` in `[p/2, p]` bounds the sum over it. -/
lemma interval_sum_le {p : ℕ} {θ j B : ℝ} (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    (hB : 0 ≤ B) (hθ0 : 0 < θ) (hj0 : 0 ≤ j) (hj : j ≤ 100) (hp : 204 * (p : ℝ) ^ θ ≤ p)
    (hS : ∀ n ∈ S, n < p ∧ (n : ℝ) + j * (n : ℝ) ^ θ < p ∧ (p : ℝ) ≤ n + j * (n : ℝ) ^ θ + (n : ℝ) ^ θ)
    (H : ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
      ∑ n ∈ Finset.Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, g n ≤ B) :
    ∑ n ∈ S, g n ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hB
  have hXS : S.max' hne ∈ S := S.max'_mem hne
  set X := S.max' hne with hX
  obtain ⟨hXp, hX1, hX2⟩ := hS X hXS
  have hXp' : (X : ℝ) ≤ p := by exact_mod_cast hXp.le
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hXθ : (X : ℝ) ^ θ ≤ (p : ℝ) ^ θ := rpow_le_rpow hX0 hXp' hθ0.le
  have hXθ0 : 0 ≤ (X : ℝ) ^ θ := rpow_nonneg hX0 _
  have hjX : j * (X : ℝ) ^ θ ≤ 100 * (p : ℝ) ^ θ := mul_le_mul hj hXθ hXθ0 (by norm_num)
  have hlow : (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ := by linarith
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hg n) (H X hlow hXp')
  intro n hn
  obtain ⟨hnp, -, hn2⟩ := hS n hn
  have hnX : n ≤ X := S.le_max' n hn
  have hnX' : (n : ℝ) ≤ X := by exact_mod_cast hnX
  have hθnX : (n : ℝ) ^ θ ≤ (X : ℝ) ^ θ := rpow_le_rpow (Nat.cast_nonneg _) hnX' hθ0.le
  have hnθp : (n : ℝ) ^ θ ≤ (p : ℝ) ^ θ :=
    rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hnp.le) hθ0.le
  have hjj : j * (n : ℝ) ^ θ ≤ j * (X : ℝ) ^ θ := mul_le_mul_of_nonneg_left hθnX hj0
  have hdiam : (X : ℝ) - (p : ℝ) ^ θ < n := by linarith
  rw [Finset.mem_Ioc, Nat.floor_natCast]
  exact ⟨(Nat.floor_lt (by linarith)).2 hdiam, hnX⟩

/-- The hypothesis of (8.1): bounds on the scale `p^θ / log p` for the sums of `|z_n|`, `n ≥ Y`,
over the intervals `(X - p^θ, X]` in `[p/2, p]`. -/
def IntHyp (Y : ℕ) (z : ℕ → ℝ) (p : ℕ) (θ M : ℝ) : Prop :=
  ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
    ∑ n ∈ Finset.Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, (if (Y : ℝ) ≤ n then |z n| else 0) ≤
      M * (p : ℝ) ^ θ / Real.log p

lemma p_large : ∃ N : ℝ, ∀ x : ℝ, N ≤ x → 101101 * x ^ θ₂ ≤ x ∧ 1 ≤ x := by
  have h := (tendsto_rpow_atTop (show (0 : ℝ) < 1 - θ₂ by norm_num [θ₂])).eventually_ge_atTop
    (101101 : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨N, fun x hx => ⟨?_, (hN x hx).2⟩⟩
  obtain ⟨h1, h2⟩ := hN x hx
  have hx0 : 0 < x := by linarith
  calc 101101 * x ^ θ₂ ≤ x ^ (1 - θ₂) * x ^ θ₂ :=
        mul_le_mul_of_nonneg_right h1 (rpow_nonneg hx0.le _)
    _ = x := by rw [← rpow_add hx0]; simp

/-- The contributing `n` of one interval: `n ≥ Y`, `θ(n) = θ`, `p` in the window `W n`. -/
abbrev contrib (Y p : ℕ) (θ : ℝ) (W : ℝ → Finset ℕ) (n : ℕ) : Prop :=
  (Y : ℝ) ≤ n ∧ thE n = θ ∧ p ∈ W n

/-- (8.1): `|(Dz)({p})| ≤ 1.001 · (101 / (99 · 0.99)) (M₁ + M₂)` if the interval sums of `|z_n|`
(`n ≥ Y`) at scale `θᵢ` are `≤ Mᵢ p^{θᵢ} / log p`. -/
theorem Dseq_pointwise : ∀ᶠ Y : ℕ in atTop, ∀ (z : ℕ → ℝ) (p : ℕ), p.Prime → Y < p →
    ∀ M₁ M₂ : ℝ, 0 ≤ M₁ → 0 ≤ M₂ → IntHyp Y z p θ₁ M₁ → IntHyp Y z p θ₂ M₂ →
      |Dseq Y z p| ≤ 1001 / 1000 * (10100 / 9801) * (M₁ + M₂) := by
  classical
  obtain ⟨N, hN⟩ := p_large
  filter_upwards [Dw_props, eventually_ge_atTop 1, eventually_ge_atTop ⌈N⌉₊] with Y hD hY1 hYN
  intro z p hp hYp M₁ M₂ hM₁ hM₂ H₁ H₂
  have hpN : N ≤ p := (Nat.le_ceil N).trans (by exact_mod_cast (hYN.trans hYp.le))
  obtain ⟨hp2, hp1⟩ := hN p hpN
  have hp0 : (0 : ℝ) < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hθ : ∀ θ, (θ = θ₁ ∨ θ = θ₂) → 0 < θ ∧ θ ≤ 1 ∧ 101101 * (p : ℝ) ^ θ ≤ p := by
    rintro θ (rfl | rfl)
    · refine ⟨θ₁_pos, θ₁_le_one, le_trans ?_ hp2⟩
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hp1 θ₁_le_θ₂) (by norm_num)
    · exact ⟨θ₂_pos, θ₂_le_one, hp2⟩
  have hwt : ∀ θ k, 0 ≤ k → 0 ≤ wt p θ k := fun θ k hk =>
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hk) hlogp.le)
      (mul_nonneg (by norm_num) (rpow_nonneg hp0.le _))
  -- one interval term
  let tm : ℝ → (ℝ → Finset ℕ) → ℝ → ℕ → ℝ := fun θ W k n =>
    if contrib Y p θ W n then |z n| * wt p θ k else 0
  have htm0 : ∀ θ W k n, 0 ≤ k → 0 ≤ tm θ W k n := by
    intro θ W k n hk
    simp only [tm]
    split_ifs
    · exact mul_nonneg (abs_nonneg _) (hwt θ k hk)
    · exact le_rfl
  let g : ℕ → ℝ := fun n =>
    (tm θ₁ win1 (100 / 99) n + tm θ₁ win2 (1 / 99) n) +
      (tm θ₂ win1 (100 / 99) n + tm θ₂ win2 (1 / 99) n)
  -- the pointwise step: `|z_n| |D_n({p})| ≤ g n`
  have key : ∀ n ∈ Finset.range p, |z n * Dw Y n p| ≤ g n := by
    intro n hn
    have hnp : n < p := Finset.mem_range.1 hn
    rw [abs_mul]
    have hg1 := htm0 θ₁ win1 (100 / 99) n (by norm_num)
    have hg2 := htm0 θ₁ win2 (1 / 99) n (by norm_num)
    have hg3 := htm0 θ₂ win1 (100 / 99) n (by norm_num)
    have hg4 := htm0 θ₂ win2 (1 / 99) n (by norm_num)
    by_cases hYn : (Y : ℝ) ≤ n
    swap
    · rw [Dw_eq_zero_of_lt (lt_of_not_ge hYn), abs_zero, mul_zero]
      simp only [g]; linarith
    obtain ⟨-, -, -, -, -, -, -, hw1, hw2⟩ := hD n hYn
    obtain ⟨hθ0, hθ1, hpθ⟩ := hθ (thE n) (thE_cases n)
    have hhl : hl (n : ℝ) = (n : ℝ) ^ thE (n : ℝ) := rfl
    have hhl0 : 0 ≤ hl (n : ℝ) := rpow_nonneg (Nat.cast_nonneg _) _
    suffices hs : |z n| * |Dw Y n p| ≤
        tm (thE n) win1 (100 / 99) n + tm (thE n) win2 (1 / 99) n by
      rcases thE_cases n with h | h
      · rw [h] at hs; simp only [g]; linarith
      · rw [h] at hs; simp only [g]; linarith
    have hga := htm0 (thE n) win1 (100 / 99) n (by norm_num)
    have hgb := htm0 (thE n) win2 (1 / 99) n (by norm_num)
    by_cases h2 : p ∈ win2 (n : ℝ)
    · obtain ⟨hlo, hhi⟩ := win2_mem h2
      have hw := hw2 p (by linarith)
      have hP : contrib Y p (thE n) win2 n := ⟨hYn, rfl, h2⟩
      have hb : tm (thE n) win2 (1 / 99) n = |z n| * wt p (thE n) (1 / 99) := by simp only [tm]; simp [hP]
      have hwb : 1 / 99 * Real.log n / (99 / 100 * hl (n : ℝ)) ≤ wt p (thE n) (1 / 99) :=
        weight_le hθ0 hθ1 hY1 hYn hnp hpθ (by rw [hhl] at hhi; linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_left (hw.trans hwb) (abs_nonneg (z n))
      linarith
    by_cases h1 : p ∈ win1 (n : ℝ)
    · obtain ⟨-, hhi⟩ := win1_mem h1
      have hw := hw1 p
      have hP : contrib Y p (thE n) win1 n := ⟨hYn, rfl, h1⟩
      have ha : tm (thE n) win1 (100 / 99) n = |z n| * wt p (thE n) (100 / 99) := by simp only [tm]; simp [hP]
      have hwa : 100 / 99 * Real.log n / (99 / 100 * hl (n : ℝ)) ≤ wt p (thE n) (100 / 99) :=
        weight_le hθ0 hθ1 hY1 hYn hnp hpθ (by rw [hhl] at hhi; linarith) (by norm_num)
      have := mul_le_mul_of_nonneg_left (hw.trans hwa) (abs_nonneg (z n))
      linarith
    · rw [Dw_eq_zero_of_not_mem h1 h2, abs_zero, mul_zero]
      linarith
  -- the interval sums
  have hsum : ∀ θ, (θ = θ₁ ∨ θ = θ₂) → ∀ M, 0 ≤ M → IntHyp Y z p θ M →
      ∀ (W : ℝ → Finset ℕ) (j : ℝ), 0 ≤ j → j ≤ 100 →
      (∀ n : ℕ, p ∈ W n → n < p ∧ (n : ℝ) + j * hl n < p ∧ (p : ℝ) ≤ n + j * hl n + hl n) →
      ∑ n ∈ (Finset.range p).filter (contrib Y p θ W), |z n| ≤ M * (p : ℝ) ^ θ / Real.log p := by
    intro θ hθ' M hM H W j hj0 hj hW
    obtain ⟨hθ0, -, hpθ⟩ := hθ θ hθ'
    have hpθ0 : 0 ≤ (p : ℝ) ^ θ := rpow_nonneg hp0.le _
    have hS : ∀ n ∈ (Finset.range p).filter (contrib Y p θ W), n < p ∧
        (n : ℝ) + j * (n : ℝ) ^ θ < p ∧ (p : ℝ) ≤ n + j * (n : ℝ) ^ θ + (n : ℝ) ^ θ := by
      intro n hn
      obtain ⟨-, -, hth, hpW⟩ := Finset.mem_filter.1 hn
      have := hW n hpW
      rw [hl_eq, hth] at this
      exact this
    calc ∑ n ∈ (Finset.range p).filter (contrib Y p θ W), |z n|
        = ∑ n ∈ (Finset.range p).filter (contrib Y p θ W), (if (Y : ℝ) ≤ n then |z n| else 0) :=
          Finset.sum_congr rfl fun n hn => by simp [(Finset.mem_filter.1 hn).2.1]
      _ ≤ M * (p : ℝ) ^ θ / Real.log p :=
          interval_sum_le _ _ (fun n => by split_ifs <;> simp)
            (div_nonneg (mul_nonneg hM hpθ0) hlogp.le) hθ0 hj0 hj (by linarith) hS H
  have hW1 : ∀ n : ℕ, p ∈ win1 (n : ℝ) →
      n < p ∧ (n : ℝ) + 0 * hl n < p ∧ (p : ℝ) ≤ n + 0 * hl n + hl n := by
    intro n h
    obtain ⟨h1, h2⟩ := win1_mem h
    refine ⟨h1, by simp; exact_mod_cast h1, by simpa using h2⟩
  have hW2 : ∀ n : ℕ, p ∈ win2 (n : ℝ) →
      n < p ∧ (n : ℝ) + 100 * hl n < p ∧ (p : ℝ) ≤ n + 100 * hl n + hl n := by
    intro n h
    obtain ⟨h1, h2⟩ := win2_mem h
    have hhl0 : 0 ≤ hl (n : ℝ) := rpow_nonneg (Nat.cast_nonneg _) _
    refine ⟨?_, h1, h2⟩
    have : (n : ℝ) < p := by linarith
    exact_mod_cast this
  -- each interval term
  have hpart : ∀ θ, (θ = θ₁ ∨ θ = θ₂) → ∀ M, 0 ≤ M → IntHyp Y z p θ M →
      ∀ (W : ℝ → Finset ℕ) (j k : ℝ), 0 ≤ j → j ≤ 100 → 0 ≤ k →
      (∀ n : ℕ, p ∈ W n → n < p ∧ (n : ℝ) + j * hl n < p ∧ (p : ℝ) ≤ n + j * hl n + hl n) →
      ∑ n ∈ Finset.range p, tm θ W k n ≤ 1001 / 1000 * k * (100 / 99) * M := by
    intro θ hθ' M hM H W j k hj0 hj hk hW
    have hpθ : 0 < (p : ℝ) ^ θ := rpow_pos_of_pos hp0 _
    have e1 : ∑ n ∈ Finset.range p, tm θ W k n =
        (∑ n ∈ (Finset.range p).filter (contrib Y p θ W), |z n|) * wt p θ k := by
      rw [Finset.sum_mul, Finset.sum_filter]
    rw [e1]
    calc (∑ n ∈ (Finset.range p).filter (contrib Y p θ W), |z n|) * wt p θ k
        ≤ (M * (p : ℝ) ^ θ / Real.log p) * wt p θ k :=
          mul_le_mul_of_nonneg_right (hsum θ hθ' M hM H W j hj0 hj hW) (hwt θ k hk)
      _ = 1001 / 1000 * k * (100 / 99) * M := by
          unfold wt; field_simp
  have hθ1' : θ₁ = θ₁ ∨ θ₁ = θ₂ := Or.inl rfl
  have hθ2' : θ₂ = θ₁ ∨ θ₂ = θ₂ := Or.inr rfl
  have p1 := hpart θ₁ hθ1' M₁ hM₁ H₁ win1 0 (100 / 99) le_rfl (by norm_num) (by norm_num) hW1
  have p2 := hpart θ₁ hθ1' M₁ hM₁ H₁ win2 100 (1 / 99) (by norm_num) le_rfl (by norm_num) hW2
  have p3 := hpart θ₂ hθ2' M₂ hM₂ H₂ win1 0 (100 / 99) le_rfl (by norm_num) (by norm_num) hW1
  have p4 := hpart θ₂ hθ2' M₂ hM₂ H₂ win2 100 (1 / 99) (by norm_num) le_rfl (by norm_num) hW2
  have hg : ∑ n ∈ Finset.range p, g n =
      ∑ n ∈ Finset.range p, tm θ₁ win1 (100 / 99) n + ∑ n ∈ Finset.range p, tm θ₁ win2 (1 / 99) n +
      (∑ n ∈ Finset.range p, tm θ₂ win1 (100 / 99) n +
        ∑ n ∈ Finset.range p, tm θ₂ win2 (1 / 99) n) := by
    simp only [g, Finset.sum_add_distrib]
  calc |Dseq Y z p| ≤ ∑ n ∈ Finset.range p, |z n * Dw Y n p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range p, g n := Finset.sum_le_sum key
    _ ≤ 1001 / 1000 * (10100 / 9801) * (M₁ + M₂) := by rw [hg]; linarith

end SF
