import SelbergFPRS.Change.Majorant
import SelbergFPRS.Change.Zeta

/-!
# Change module: the terms which determine the constant (Lemma 8.2), and fourth powers

On the intervals `I = (X - H, X]` of (8.5) (`H = p^θ`, `p/2 ≤ X - H`, `X ≤ p`):
* `T1_interval`: the terms `n = k⁴ q` with `k ≥ 2`, `q > Y` prime contribute at most
  `(2(ζ(4) - 1)/(θ - 0.005) + η) ε H / log p`: Brun–Titchmarsh (2.3) for `k⁴ ≤ p^{1/200}`
  (8.8), trivial counting `H/k⁴ + 1` for the larger `k ≤ p^{1/4}`;
* `fourth_interval`: there are at most two fourth powers in `I`, which is `o(H / log p)`.
-/

noncomputable section
open Real Finset

namespace SF
namespace ChangeAux

lemma theta_range {θ : ℝ} (hθ : θ = θ₁ ∨ θ = θ₂) : 8 / 25 ≤ θ ∧ θ ≤ 51 / 100 := by
  rcases hθ with rfl | rfl <;> norm_num [θ₁, θ₂]

lemma mem_I {X H : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊) :
    X - H < n ∧ (n : ℝ) ≤ X :=
  ⟨Nat.lt_of_floor_lt (mem_Ioc.1 hn).1, (Nat.cast_le.2 (mem_Ioc.1 hn).2).trans (Nat.floor_le hX)⟩

lemma le_rpow_quarter {k : ℕ} {p : ℝ} (hp : 0 ≤ p) (h : (k : ℝ) ^ 4 ≤ p) :
    (k : ℝ) ≤ p ^ ((1 : ℝ) / 4) := by
  by_contra hlt
  push_neg at hlt
  have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hp _) (by norm_num : (4 : ℕ) ≠ 0)
  rw [← Real.rpow_natCast (p ^ ((1 : ℝ) / 4)), ← Real.rpow_mul hp] at this
  norm_num at this
  linarith

/-! ### The terms `k⁴ q` -/

/-- Exchanging the sums in `∑_{n ∈ I} T1(n)`. -/
lemma T1_sum_le (Y : ℕ) (d : ℕ → ℝ) (ε : ℝ) (hd : ∀ q, |d q| ≤ ε) (a b : ℕ) :
    ∑ n ∈ Ioc a b, T1 Y d n ≤ ε * ∑ k ∈ Icc 2 b,
      (((range (b + 1)).filter (fun q => q.Prime ∧ k ^ 4 * q ∈ Ioc a b)).card : ℝ) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hd 0)
  have hnn : ∀ n k q : ℕ, 0 ≤ (if n = k ^ 4 * q ∧ q.Prime then ε else 0) := by
    intro n k q; split_ifs <;> linarith
  calc ∑ n ∈ Ioc a b, T1 Y d n
      ≤ ∑ n ∈ Ioc a b, ∑ k ∈ Icc 2 b, ∑ q ∈ range (b + 1),
          (if n = k ^ 4 * q ∧ q.Prime then ε else 0) := by
        refine sum_le_sum fun n hn => ?_
        have hnb : n ≤ b := (mem_Ioc.1 hn).2
        unfold T1
        calc ∑ k ∈ Icc 2 n, ∑ q ∈ range (n + 1),
              (if n = k ^ 4 * q ∧ q.Prime ∧ Y < q then |d q| else 0)
            ≤ ∑ k ∈ Icc 2 n, ∑ q ∈ range (n + 1), (if n = k ^ 4 * q ∧ q.Prime then ε else 0) := by
              refine sum_le_sum fun k _ => sum_le_sum fun q _ => ?_
              split_ifs with h1 h2 h2
              · exact hd q
              · exact absurd ⟨h1.1, h1.2.1⟩ h2
              · exact hε
              · exact le_rfl
          _ ≤ ∑ k ∈ Icc 2 n, ∑ q ∈ range (b + 1), (if n = k ^ 4 * q ∧ q.Prime then ε else 0) :=
              sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg
                (range_subset_range.2 (by omega)) (fun q _ _ => hnn n k q)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hnb)
                (fun k _ _ => sum_nonneg fun q _ => hnn n k q)
    _ = ∑ k ∈ Icc 2 b, ∑ q ∈ range (b + 1), ∑ n ∈ Ioc a b,
          (if n = k ^ 4 * q ∧ q.Prime then ε else 0) := by
        rw [sum_comm]; refine sum_congr rfl fun k _ => ?_; rw [sum_comm]
    _ = ∑ k ∈ Icc 2 b, ∑ q ∈ range (b + 1),
          (if q.Prime ∧ k ^ 4 * q ∈ Ioc a b then ε else 0) := by
        refine sum_congr rfl fun k _ => sum_congr rfl fun q _ => ?_
        by_cases hq : q.Prime <;> by_cases hm : k ^ 4 * q ∈ Ioc a b <;> simp [hq, hm]
    _ = _ := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- (8.8): the terms which determine the constant. -/
lemma T1_interval (hBT : BrunTitchmarsh) : ∀ η : ℝ, 0 < η → ∃ N : ℝ, ∀ (Y : ℕ) (d : ℕ → ℝ)
    (ε : ℝ), (∀ q, |d q| ≤ ε) → ∀ p : ℕ, N ≤ (p : ℝ) →
    ∀ θ : ℝ, (θ = θ₁ ∨ θ = θ₂) → ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
      ∑ n ∈ Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, T1 Y d n ≤
        (2 * (π ^ 4 / 90 - 1) / (θ - 1 / 200) + η) * ε * (p : ℝ) ^ θ / Real.log p := by
  intro η hη
  obtain ⟨y₀, hy₀⟩ := hBT η hη
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 63 / 200 by norm_num)).eventually_ge_atTop (max y₀ 2))
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 199 / 200 by norm_num)).eventually_ge_atTop 2)
  obtain ⟨N4, hN4⟩ := Filter.eventually_atTop.1
    (eventually_log_le (1 / 400) (η / 8) (by norm_num) (by linarith))
  obtain ⟨N5, hN5⟩ := Filter.eventually_atTop.1
    (eventually_log_le (7 / 100) (η / 4) (by norm_num) (by linarith))
  refine ⟨max (max (max N2 N3) (max N4 N5)) 2, ?_⟩
  intro Y d ε hd p hp θ hθ X hXH hXp
  have hp2 : (2 : ℝ) ≤ p := le_trans (le_max_right _ _) hp
  have hpN : max (max N2 N3) (max N4 N5) ≤ (p : ℝ) := le_trans (le_max_left _ _) hp
  have hC2 := hN2 p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN)
  have hC3 := hN3 p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN)
  have hC4 := hN4 p (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN)
  have hC5 := hN5 p (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN)
  obtain ⟨hθ1, hθ2⟩ := theta_range hθ
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hL : 0 < Real.log p := Real.log_pos (by linarith)
  set H := (p : ℝ) ^ θ with hHdef
  have hH : 0 < H := Real.rpow_pos_of_pos hp0 _
  have hX0 : 0 ≤ X := by linarith
  set a := ⌊X - H⌋₊ with ha
  set b := ⌊X⌋₊ with hb
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hd 0)
  set T := θ - 1 / 200 with hTdef
  have hT : 63 / 200 ≤ T := by rw [hTdef]; linarith
  have hT0 : 0 < T := by linarith
  set Z4 := π ^ 4 / 90 - 1 with hZ4def
  have hZ4 : Z4 ≤ 1 / 10 := by
    have h1 : π ^ 4 < (3.15 : ℝ) ^ 4 := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by norm_num)
    rw [hZ4def]; norm_num at h1 ⊢; linarith
  set K0 := (2 + η) * H / (T * Real.log p) with hK0
  have hK0pos : 0 ≤ K0 := by
    rw [hK0]; exact div_nonneg (mul_nonneg (by linarith) hH.le) (mul_nonneg hT0.le hL.le)
  have hq200 : (p : ℝ) ^ ((1 : ℝ) / 200) ≤ p / 2 := by
    have e : (p : ℝ) = p ^ ((199 : ℝ) / 200) * p ^ ((1 : ℝ) / 200) := by
      rw [← Real.rpow_add hp0]; norm_num
    have h0 : 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 200) := Real.rpow_nonneg hp0.le _
    have : 2 * (p : ℝ) ^ ((1 : ℝ) / 200) ≤ p := by
      conv_rhs => rw [e]
      exact mul_le_mul_of_nonneg_right hC3 h0
    linarith
  set Q : ℕ → Finset ℕ := fun k => (range (b + 1)).filter (fun q => q.Prime ∧ k ^ 4 * q ∈ Ioc a b)
    with hQ
  -- small `k`: Brun–Titchmarsh
  have hsmall : ∀ k ∈ Icc 2 b, (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200) →
      ((Q k).card : ℝ) ≤ K0 * (1 / (k : ℝ) ^ 4) := by
    intro k hk hsm
    have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
    have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by
      have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity
    have hk4n : 0 < k ^ 4 := pow_pos (by omega) 4
    have hu : 1 ≤ (X - H) / (k : ℝ) ^ 4 := by rw [le_div_iff₀ hk4]; linarith
    have hyT : (p : ℝ) ^ T ≤ H / (k : ℝ) ^ 4 := by
      rw [hTdef, Real.rpow_sub hp0]
      exact div_le_div_of_nonneg_left hH.le hk4 hsm
    have hy0 : max y₀ 2 ≤ H / (k : ℝ) ^ 4 :=
      hC2.trans ((Real.rpow_le_rpow_of_exponent_le hp1 hT).trans hyT)
    have hlogy : T * Real.log p ≤ Real.log (H / (k : ℝ) ^ 4) := by
      rw [← Real.log_rpow hp0]
      exact Real.log_le_log (Real.rpow_pos_of_pos hp0 _) hyT
    have hBTk := hy₀ ((X - H) / (k : ℝ) ^ 4) (H / (k : ℝ) ^ 4) hu ((le_max_left _ _).trans hy0)
    have hcast : (k : ℝ) ^ 4 = ((k ^ 4 : ℕ) : ℝ) := by push_cast; rfl
    have e1 : ⌊(X - H) / (k : ℝ) ^ 4⌋₊ = a / k ^ 4 := by
      rw [hcast, Nat.floor_div_natCast]
    have e2 : ⌊(X - H) / (k : ℝ) ^ 4 + H / (k : ℝ) ^ 4⌋₊ = b / k ^ 4 := by
      rw [← add_div, sub_add_cancel, hcast, Nat.floor_div_natCast]
    have hsub : Q k ⊆ (Ioc ⌊(X - H) / (k : ℝ) ^ 4⌋₊
        ⌊(X - H) / (k : ℝ) ^ 4 + H / (k : ℝ) ^ 4⌋₊).filter Nat.Prime := by
      intro q hq
      obtain ⟨-, hqp, hqI⟩ := mem_filter.1 hq
      obtain ⟨h1, h2⟩ := mem_Ioc.1 hqI
      rw [mem_filter, e1, e2, mem_Ioc]
      refine ⟨⟨(Nat.div_lt_iff_lt_mul hk4n).2 (by rw [mul_comm]; exact h1),
        (Nat.le_div_iff_mul_le hk4n).2 (by rw [mul_comm]; exact h2)⟩, hqp⟩
    have hy : 0 < H / (k : ℝ) ^ 4 := div_pos hH hk4
    calc ((Q k).card : ℝ) ≤ (((Ioc ⌊(X - H) / (k : ℝ) ^ 4⌋₊
          ⌊(X - H) / (k : ℝ) ^ 4 + H / (k : ℝ) ^ 4⌋₊).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ (2 + η) * (H / (k : ℝ) ^ 4) / Real.log (H / (k : ℝ) ^ 4) := hBTk
      _ ≤ (2 + η) * (H / (k : ℝ) ^ 4) / (T * Real.log p) :=
          div_le_div_of_nonneg_left (mul_nonneg (by linarith) hy.le)
            (mul_pos hT0 hL) hlogy
      _ = K0 * (1 / (k : ℝ) ^ 4) := by rw [hK0]; field_simp
  -- large `k`: trivial counting
  have hlarge : ∀ k ∈ Icc 2 b,
      ((Q k).card : ℝ) ≤ if k ^ 4 ≤ b then H / (k : ℝ) ^ 4 + 1 else 0 := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
    have hk4 : (0 : ℝ) < (k : ℝ) ^ 4 := by
      have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity
    split_ifs with hkb
    · refine card_le_of_spread (Q k) hk4 hH.le ?_
      intro q1 hq1 q2 hq2 _
      have h1 := mem_I hX0 (mem_filter.1 hq1).2.2
      have h2 := mem_I hX0 (mem_filter.1 hq2).2.2
      push_cast at h1 h2
      nlinarith [h1.1, h2.2]
    · have : Q k = ∅ := by
        rw [hQ, filter_eq_empty_iff]
        rintro q - ⟨hqp, hqI⟩
        have h2 := (mem_Ioc.1 hqI).2
        exact hkb (le_trans (Nat.le_mul_of_pos_right _ hqp.pos) h2)
      rw [this]; simp
  -- summing over `k`
  have hsum : ∑ k ∈ Icc 2 b, ((Q k).card : ℝ) ≤
      K0 * Z4 + (2 * H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ + (p : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 2 b)
      (fun k : ℕ => (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200))]
    apply add_le_add
    · calc ∑ k ∈ (Icc 2 b).filter (fun k : ℕ => (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200)),
            ((Q k).card : ℝ)
          ≤ ∑ k ∈ (Icc 2 b).filter (fun k : ℕ => (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200)),
            K0 * (1 / (k : ℝ) ^ 4) :=
            sum_le_sum fun k hk => hsmall k (mem_filter.1 hk).1 (mem_filter.1 hk).2
        _ = K0 * ∑ k ∈ (Icc 2 b).filter (fun k : ℕ => (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200)),
            1 / (k : ℝ) ^ 4 := by rw [mul_sum]
        _ ≤ K0 * Z4 := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (zeta4_partial (b + 1))) hK0pos
            refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => by positivity)
            have := mem_Icc.1 (mem_filter.1 hk).1
            exact mem_Ico.2 ⟨this.1, by omega⟩
    · set B := ((Icc 2 b).filter (fun k : ℕ => ¬ (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200))).filter
        (fun k => k ^ 4 ≤ b) with hB
      have hq400 : (0 : ℝ) < (p : ℝ) ^ ((1 : ℝ) / 400) := Real.rpow_pos_of_pos hp0 _
      have hterm : ∀ k ∈ B, H / (k : ℝ) ^ 4 + 1 ≤
          H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ * ((k : ℝ) ^ 2)⁻¹ + 1 := by
        intro k hk
        obtain ⟨hk1, -⟩ := mem_filter.1 hk
        obtain ⟨hkI, hns⟩ := mem_filter.1 hk1
        have hk2 : 2 ≤ k := (mem_Icc.1 hkI).1
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have hlt : (p : ℝ) ^ ((1 : ℝ) / 400) < (k : ℝ) ^ 2 := by
          by_contra hle
          push_neg at hle
          have := pow_le_pow_left₀ (sq_nonneg (k : ℝ)) hle 2
          rw [← Real.rpow_natCast ((p : ℝ) ^ ((1 : ℝ) / 400)), ← Real.rpow_mul hp0.le] at this
          norm_num at this
          exact hns (by rw [show (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 by ring]; norm_num; exact this)
        have e : H / (k : ℝ) ^ 4 = H * ((k : ℝ) ^ 2)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
          field_simp
        rw [e]
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_anti₀ hq400 hlt.le) hH.le)
          (inv_nonneg.2 (sq_nonneg (k : ℝ)))
        linarith
      have hinv : ∑ k ∈ B, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
        calc ∑ k ∈ B, ((k : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Ioo 0 (b + 1), ((k : ℝ) ^ 2)⁻¹ := by
              refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => by positivity)
              have := mem_Icc.1 (mem_filter.1 (mem_filter.1 hk).1).1
              exact mem_Ioo.2 ⟨by omega, by omega⟩
          _ ≤ 2 / ((0 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 0 (b + 1)
          _ = 2 := by norm_num
      have hcard : (B.card : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := by
        have hsub : B ⊆ Icc 1 ⌊(p : ℝ) ^ ((1 : ℝ) / 4)⌋₊ := by
          intro k hk
          obtain ⟨hk1, hkb⟩ := mem_filter.1 hk
          have hk2 : 2 ≤ k := (mem_Icc.1 (mem_filter.1 hk1).1).1
          have hkb' : (k : ℝ) ^ 4 ≤ p := by
            have : ((k ^ 4 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
            push_cast at this
            linarith [Nat.floor_le hX0]
          exact mem_Icc.2 ⟨by omega, Nat.le_floor (le_rpow_quarter hp0.le hkb')⟩
        have h1 := card_le_card hsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact (Nat.cast_le.2 h1).trans (Nat.floor_le (Real.rpow_nonneg hp0.le _))
      calc ∑ k ∈ (Icc 2 b).filter (fun k : ℕ => ¬ (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200)),
            ((Q k).card : ℝ)
          ≤ ∑ k ∈ (Icc 2 b).filter (fun k : ℕ => ¬ (k : ℝ) ^ 4 ≤ (p : ℝ) ^ ((1 : ℝ) / 200)),
            (if k ^ 4 ≤ b then H / (k : ℝ) ^ 4 + 1 else 0) :=
            sum_le_sum fun k hk => hlarge k (mem_filter.1 hk).1
        _ = ∑ k ∈ B, (H / (k : ℝ) ^ 4 + 1) := by
            rw [hB]; exact (sum_filter (fun k => k ^ 4 ≤ b) (fun k => H / (k : ℝ) ^ 4 + 1)).symm
        _ ≤ ∑ k ∈ B, (H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ * ((k : ℝ) ^ 2)⁻¹ + 1) :=
            sum_le_sum hterm
        _ = H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ * ∑ k ∈ B, ((k : ℝ) ^ 2)⁻¹ + B.card := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ * 2 + (p : ℝ) ^ ((1 : ℝ) / 4) :=
            add_le_add (mul_le_mul_of_nonneg_left hinv
              (mul_nonneg hH.le (inv_nonneg.2 hq400.le))) hcard
        _ = 2 * H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ + (p : ℝ) ^ ((1 : ℝ) / 4) := by ring
  -- the final numerical comparison
  set Hl := H / Real.log p with hHl
  have hHl0 : 0 ≤ Hl := div_nonneg hH.le hL.le
  have hk0 : K0 * Z4 = (2 * Z4 / T) * Hl + (η * Z4 / T) * Hl := by
    rw [hK0, hHl]; field_simp
  have hZT : η * Z4 / T ≤ η / 2 := by
    rw [div_le_iff₀ hT0]
    have : Z4 ≤ T / 2 := by linarith
    nlinarith
  have hb4 : 2 * H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ ≤ η / 4 * Hl := by
    have hq400 : (0 : ℝ) < (p : ℝ) ^ ((1 : ℝ) / 400) := Real.rpow_pos_of_pos hp0 _
    rw [hHl, ← div_eq_mul_inv, div_le_iff₀ hq400]
    have : η / 4 * (H / Real.log p) * (p : ℝ) ^ ((1 : ℝ) / 400) =
        H * (η / 4 * (p : ℝ) ^ ((1 : ℝ) / 400)) / Real.log p := by ring
    rw [this, le_div_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_left hC4 hH.le]
  have hb5 : (p : ℝ) ^ ((1 : ℝ) / 4) ≤ η / 4 * Hl := by
    have e : (p : ℝ) ^ ((8 : ℝ) / 25) = p ^ ((1 : ℝ) / 4) * p ^ ((7 : ℝ) / 100) := by
      rw [← Real.rpow_add hp0]; norm_num
    have hH8 : (p : ℝ) ^ ((8 : ℝ) / 25) ≤ H := Real.rpow_le_rpow_of_exponent_le hp1 hθ1
    have h0 : 0 ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hp0.le _
    rw [hHl, show η / 4 * (H / Real.log p) = η / 4 * H / Real.log p by ring, le_div_iff₀ hL]
    have := mul_le_mul_of_nonneg_left hC5 h0
    nlinarith
  calc ∑ n ∈ Ioc a b, T1 Y d n ≤ ε * ∑ k ∈ Icc 2 b, ((Q k).card : ℝ) := T1_sum_le Y d ε hd a b
    _ ≤ ε * (K0 * Z4 + (2 * H * ((p : ℝ) ^ ((1 : ℝ) / 400))⁻¹ + (p : ℝ) ^ ((1 : ℝ) / 4))) :=
        mul_le_mul_of_nonneg_left hsum hε
    _ ≤ ε * ((2 * Z4 / T + η) * Hl) := by
        refine mul_le_mul_of_nonneg_left ?_ hε
        have h1 : (η * Z4 / T) * Hl ≤ η / 2 * Hl := mul_le_mul_of_nonneg_right hZT hHl0
        have e : (2 * Z4 / T + η) * Hl = (2 * Z4 / T) * Hl + η / 2 * Hl + η / 4 * Hl +
            η / 4 * Hl := by ring
        rw [e, hk0]
        linarith
    _ = (2 * Z4 / T + η) * ε * H / Real.log p := by rw [hHl]; ring

/-! ### Fourth powers -/

lemma fourth_count (p : ℕ) {X H : ℝ} (hp : 1 ≤ (p : ℝ)) (hXH : (p : ℝ) / 2 ≤ X - H)
    (hXp : X ≤ p) (hH : 0 ≤ H) :
    ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, fourthInd n ≤ H / ((p : ℝ) ^ ((3 : ℝ) / 4) / 2) + 1 := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hX0 : 0 ≤ X := by linarith
  set I := Ioc ⌊X - H⌋₊ ⌊X⌋₊
  set S := (range (⌊X⌋₊ + 1)).filter (fun k => k ^ 4 ∈ I)
  have h1 : ∑ n ∈ I, fourthInd n ≤ (S.card : ℝ) := by
    have hmem : ∀ n ∈ I, (∃ k ∈ range (n + 1), k ^ 4 = n) → n ∈ S.image (fun k => k ^ 4) := by
      intro n hnI ⟨k, hk, hkn⟩
      have hnb : n ≤ ⌊X⌋₊ := (mem_Ioc.1 hnI).2
      refine mem_image.2 ⟨k, mem_filter.2 ⟨mem_range.2 ?_, by rw [hkn]; exact hnI⟩, hkn⟩
      have := mem_range.1 hk
      omega
    calc ∑ n ∈ I, fourthInd n
        ≤ ∑ n ∈ I, (if n ∈ S.image (fun k => k ^ 4) then (1 : ℝ) else 0) := by
          refine sum_le_sum fun n hn => ?_
          unfold fourthInd
          split_ifs with h1 h2 <;> first | exact absurd (hmem n hn h1) h2 | norm_num
      _ = ∑ n ∈ I ∩ S.image (fun k => k ^ 4), (1 : ℝ) := sum_ite_mem _ _ _
      _ = ((I ∩ S.image (fun k => k ^ 4)).card : ℝ) := by simp
      _ ≤ (S.card : ℝ) := by
          exact_mod_cast (card_le_card inter_subset_right).trans card_image_le
  have hq : (0 : ℝ) < (p : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hp0 _
  have e34 : (p : ℝ) ^ ((3 : ℝ) / 4) * p ^ ((1 : ℝ) / 4) = p := by
    rw [← Real.rpow_add hp0]; norm_num
  have hD : 0 < (p : ℝ) ^ ((3 : ℝ) / 4) / 2 := by
    have := Real.rpow_pos_of_pos hp0 ((3 : ℝ) / 4); linarith
  refine h1.trans (card_le_of_spread S hD hH ?_)
  intro a ha b hb hab
  have hA := mem_I hX0 (mem_filter.1 ha).2
  have hB := mem_I hX0 (mem_filter.1 hb).2
  push_cast at hA hB
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have ha_le : (a : ℝ) ≤ p ^ ((1 : ℝ) / 4) := le_rpow_quarter hp0.le (by linarith [hA.2])
  have ha3 : (p : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤ (a : ℝ) ^ 3 := by
    have h2 : (p : ℝ) ^ ((3 : ℝ) / 4) / 2 * p ^ ((1 : ℝ) / 4) ≤ (a : ℝ) ^ 3 * p ^ ((1 : ℝ) / 4) := by
      have : (p : ℝ) ^ ((3 : ℝ) / 4) / 2 * p ^ ((1 : ℝ) / 4) = p / 2 := by
        rw [div_mul_eq_mul_div, e34]
      rw [this]
      have h3 : (a : ℝ) ^ 4 ≤ (a : ℝ) ^ 3 * p ^ ((1 : ℝ) / 4) := by
        rw [show (a : ℝ) ^ 4 = (a : ℝ) ^ 3 * a by ring]
        exact mul_le_mul_of_nonneg_left ha_le (pow_nonneg ha0 3)
      linarith [hA.1]
    exact le_of_mul_le_mul_right h2 hq
  have hdiff : ((b : ℝ) - a) * (a : ℝ) ^ 3 ≤ (b : ℝ) ^ 4 - (a : ℝ) ^ 4 := by
    have e : (b : ℝ) ^ 4 - (a : ℝ) ^ 4 =
        ((b : ℝ) - a) * ((b : ℝ) ^ 3 + (b : ℝ) ^ 2 * a + b * (a : ℝ) ^ 2 + (a : ℝ) ^ 3) := by ring
    rw [e]
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have : (a : ℝ) ^ 3 ≤ (b : ℝ) ^ 3 + (b : ℝ) ^ 2 * a + b * (a : ℝ) ^ 2 + (a : ℝ) ^ 3 := by
      have := pow_nonneg hb0 3; have := mul_nonneg (pow_nonneg hb0 2) ha0
      have := mul_nonneg hb0 (pow_nonneg ha0 2); linarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  calc ((b : ℝ) - a) * ((p : ℝ) ^ ((3 : ℝ) / 4) / 2) ≤ ((b : ℝ) - a) * (a : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left ha3 (by linarith)
    _ ≤ (b : ℝ) ^ 4 - (a : ℝ) ^ 4 := hdiff
    _ ≤ H := by linarith [hA.1, hB.2]

/-- At most `o(p^θ / log p)` fourth powers lie in the intervals of (8.5). -/
lemma fourth_interval : ∀ η : ℝ, 0 < η → ∃ N : ℝ, ∀ p : ℕ, N ≤ (p : ℝ) →
    ∀ θ : ℝ, (θ = θ₁ ∨ θ = θ₂) → ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
      ∑ n ∈ Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, fourthInd n ≤ η * (p : ℝ) ^ θ / Real.log p := by
  intro η hη
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1
    (eventually_log_le (8 / 25) (η / 2) (by norm_num) (by linarith))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (show (0 : ℝ) < 6 / 25 by norm_num)).eventually_ge_atTop 2)
  refine ⟨max (max N1 N2) 2, ?_⟩
  intro p hp θ hθ X hXH hXp
  have hp2 : (2 : ℝ) ≤ p := le_trans (le_max_right _ _) hp
  have hC1 := hN1 p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp)
  have hC2 := hN2 p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp)
  obtain ⟨hθ1, hθ2⟩ := theta_range hθ
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hL : 0 < Real.log p := Real.log_pos (by linarith)
  have hH : 0 < (p : ℝ) ^ θ := Real.rpow_pos_of_pos hp0 _
  have hcount := fourth_count p hp1 hXH hXp hH.le
  -- `2 p^θ ≤ p^{3/4}`
  have hHD : (p : ℝ) ^ θ / ((p : ℝ) ^ ((3 : ℝ) / 4) / 2) ≤ 1 := by
    have e : (p : ℝ) ^ ((3 : ℝ) / 4) = p ^ ((51 : ℝ) / 100) * p ^ ((6 : ℝ) / 25) := by
      rw [← Real.rpow_add hp0]; norm_num
    have h51 : (p : ℝ) ^ θ ≤ p ^ ((51 : ℝ) / 100) := Real.rpow_le_rpow_of_exponent_le hp1 hθ2
    have h0 : 0 ≤ (p : ℝ) ^ ((51 : ℝ) / 100) := Real.rpow_nonneg hp0.le _
    have hD : 0 < (p : ℝ) ^ ((3 : ℝ) / 4) / 2 := by
      have := Real.rpow_pos_of_pos hp0 ((3 : ℝ) / 4); linarith
    rw [div_le_one hD, e]
    nlinarith [mul_le_mul_of_nonneg_left hC2 h0]
  have h2 : (2 : ℝ) ≤ η * (p : ℝ) ^ θ / Real.log p := by
    rw [le_div_iff₀ hL]
    have h8 : (p : ℝ) ^ ((8 : ℝ) / 25) ≤ p ^ θ := Real.rpow_le_rpow_of_exponent_le hp1 hθ1
    nlinarith
  linarith

end ChangeAux
end SF
