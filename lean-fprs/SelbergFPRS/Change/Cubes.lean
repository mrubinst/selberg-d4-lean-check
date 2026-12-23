import SelbergFPRS.Change.Majorant
import SelbergFPRS.Change.CubesAux

/-!
# Change module: Lemma 8.1, multiples of large cubes in short intervals

For `n` in `I = (X - H, X]`, `H = p^θ`, divisible by `q^3` with `q > P` prime and `j = v_q(n)`:
* (8.6a) if `q^j ≤ p^{1/20}`, split off `q^j` and apply Shiu's theorem (2.4) on `I / q^j`;
  the total is `≪ H / (P log p)`;
* otherwise `k = q^{⌊j/3⌋} > p^{1/100}` has `k³ ∣ n`; we use `G(n) ≤ n^{1/500}` and count
  multiples of `k³` for `k ≤ p^{1/4}`, and the pairs `(k, m)`, `n = k³ m`, `m < p^{1/4}` for
  larger `k` (8.7).
-/

noncomputable section
open Real Finset
open scoped Classical

namespace SF
namespace ChangeAux

variable {P : ℝ} {S : ℕ → Prop} {f : ℕ → ℕ → ℝ}

/-- (8.6a): exact prime powers `q^j ≤ p^{1/20}` with `q > P`, `j ≥ 3`. -/
lemma small_part {CS X₀ : ℝ} (hCS : 0 ≤ CS)
    (hshiu : ∀ X H : ℝ, X₀ ≤ X → X ^ ((1 : ℝ) / 4) ≤ H → H ≤ X →
      ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n ≤ CS * H / Real.log X)
    (hf : LocMaj P S f) (hP : 16 ≤ P) {p : ℕ} (hp1 : 1 ≤ (p : ℝ))
    (hpX : X₀ ≤ (p : ℝ) ^ ((19 : ℝ) / 20) / 2) (hp2 : 2 ≤ (p : ℝ) ^ ((9 : ℝ) / 20))
    (hlogp : 0 < Real.log p) {θ : ℝ} (hθ : 8 / 25 ≤ θ) {X : ℝ}
    (hX1 : (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ) (hX2 : X ≤ p) :
    ∑ n ∈ Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, mf f n * sInd P p n ≤
      32768 * CS / P * ((p : ℝ) ^ θ / Real.log p) := by
  set u : ℝ := (p : ℝ) with hu
  set H : ℝ := u ^ θ with hHdef
  set I := Ioc ⌊X - H⌋₊ ⌊X⌋₊ with hIdef
  have hu0 : 0 < u := by linarith
  have hH0 : 0 < H := Real.rpow_pos_of_pos hu0 θ
  have hXu : u / 2 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hHX : H ≤ X := by linarith
  have hP0 : 0 < P := by linarith
  have hI : ∀ n ∈ I, X - H < n ∧ (n : ℝ) ≤ X := fun n hn => mem_Ioc_floor hX0 hn
  have hnp : ∀ n ∈ I, n ≤ p := fun n hn => by
    have h := (hI n hn).2.trans hX2; rw [hu] at h; exact_mod_cast h
  set K : ℝ := 2 * CS * H / Real.log u with hK
  have hK0 : 0 ≤ K := by positivity
  -- the bound for one exact prime power
  have hqj : ∀ q j : ℕ, q.Prime → (q : ℝ) ^ j ≤ u ^ ((1 : ℝ) / 20) →
      ∑ n ∈ I.filter (fun n => n.factorization q = j), mf f n ≤
        f q j * K * ((1 : ℝ) / q) ^ j := by
    intro q j hq hs
    set Q : ℝ := (q : ℝ) ^ j with hQ
    have hQ0 : 0 < Q := pow_pos (by exact_mod_cast hq.pos) j
    refine (mf_sum_Ioc_vq_le f hf.zero hf.nonneg hq j _ _).trans ?_
    have e1 : ⌊X - H⌋₊ / q ^ j = ⌊X / Q - H / Q⌋₊ := by
      rw [show X / Q - H / Q = (X - H) / ((q ^ j : ℕ) : ℝ) by push_cast; ring,
        Nat.floor_div_natCast]
    have e2 : ⌊X⌋₊ / q ^ j = ⌊X / Q⌋₊ := by
      rw [show X / Q = X / ((q ^ j : ℕ) : ℝ) by push_cast; ring, Nat.floor_div_natCast]
    rw [e1, e2]
    have h20 : 0 < u ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hu0 _
    -- `X / Q ≥ u^{19/20} / 2 ≥ u^{1/2}`
    have hXQ : u ^ ((19 : ℝ) / 20) / 2 ≤ X / Q := by
      have e : u ^ ((19 : ℝ) / 20) = u / u ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_one_sub' hu0.le (by norm_num)]; norm_num
      rw [e]
      calc u / u ^ ((1 : ℝ) / 20) / 2 = (u / 2) / u ^ ((1 : ℝ) / 20) := by ring
        _ ≤ X / u ^ ((1 : ℝ) / 20) := div_le_div_of_nonneg_right hXu h20.le
        _ ≤ X / Q := div_le_div_of_nonneg_left hX0 hQ0 hs
    have hhalf : u ^ ((1 : ℝ) / 2) ≤ X / Q := by
      have e : u ^ ((19 : ℝ) / 20) = u ^ ((9 : ℝ) / 20) * u ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hu0]; norm_num
      have : 0 ≤ u ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hu0.le _
      nlinarith
    have hlogXQ : (1 / 2) * Real.log u ≤ Real.log (X / Q) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hu0 _) hhalf
      rwa [Real.log_rpow hu0] at this
    -- Shiu's conditions
    have hroot : (X / Q) ^ ((1 : ℝ) / 4) ≤ H / Q := by
      rw [Real.div_rpow hX0 hQ0.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hQ0 _) hQ0]
      have eQ : Q = Q ^ ((1 : ℝ) / 4) * Q ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_add hQ0]; norm_num
      have h1 : X ^ ((1 : ℝ) / 4) ≤ u ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hX0 hX2 (by norm_num)
      have h2 : Q ^ ((3 : ℝ) / 4) ≤ u ^ ((3 : ℝ) / 80) := by
        calc Q ^ ((3 : ℝ) / 4) ≤ (u ^ ((1 : ℝ) / 20)) ^ ((3 : ℝ) / 4) :=
              Real.rpow_le_rpow hQ0.le hs (by norm_num)
          _ = u ^ ((3 : ℝ) / 80) := by rw [← Real.rpow_mul hu0.le]; norm_num
      have h3 : u ^ ((1 : ℝ) / 4) * u ^ ((3 : ℝ) / 80) ≤ H := by
        rw [← Real.rpow_add hu0]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      have h4 : X ^ ((1 : ℝ) / 4) * Q ^ ((3 : ℝ) / 4) ≤ H :=
        (mul_le_mul h1 h2 (Real.rpow_nonneg hQ0.le _) (Real.rpow_nonneg hu0.le _)).trans h3
      have hQq : 0 ≤ Q ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hQ0.le _
      calc X ^ ((1 : ℝ) / 4) * Q = Q ^ ((1 : ℝ) / 4) * (X ^ ((1 : ℝ) / 4) * Q ^ ((3 : ℝ) / 4)) := by
            conv_lhs => rw [eQ]
            ring
        _ ≤ Q ^ ((1 : ℝ) / 4) * H := mul_le_mul_of_nonneg_left h4 hQq
        _ = H * Q ^ ((1 : ℝ) / 4) := by ring
    have hsh := hshiu (X / Q) (H / Q) (hpX.trans hXQ) hroot
      (div_le_div_of_nonneg_right hHX hQ0.le)
    have hbound : CS * (H / Q) / Real.log (X / Q) ≤ K * ((1 : ℝ) / q) ^ j := by
      have hl : 0 < (1 / 2) * Real.log u := by positivity
      calc CS * (H / Q) / Real.log (X / Q) ≤ CS * (H / Q) / ((1 / 2) * Real.log u) :=
            div_le_div_of_nonneg_left (by positivity) hl hlogXQ
        _ = K * ((1 : ℝ) / q) ^ j := by
            rw [hK, one_div_pow, hQ]; field_simp
    calc f q j * ∑ m ∈ Ioc ⌊X / Q - H / Q⌋₊ ⌊X / Q⌋₊, mf f m
        ≤ f q j * (K * ((1 : ℝ) / q) ^ j) :=
          mul_le_mul_of_nonneg_left (hsh.trans hbound) (hf.nonneg q j)
      _ = f q j * K * ((1 : ℝ) / q) ^ j := by ring
  -- the union bound
  set Qs := (range (p + 1)).filter (fun q : ℕ => q.Prime ∧ P < (q : ℝ))
  set B := (Qs ×ˢ Ico 3 (p + 1)).filter (fun y : ℕ × ℕ => (y.1 : ℝ) ^ y.2 ≤ u ^ ((1 : ℝ) / 20))
  have hU := sum_ind_le_union I B (fun y => I.filter (fun n => n.factorization y.1 = y.2))
    (mf f) (sInd P p) (mf_nonneg hf.nonneg) (sInd_nonneg P p) (sInd_le_one P p) (by
      intro n hn hs
      have hex : ∃ q ∈ n.primeFactors, P < q ∧ 3 ≤ n.factorization q ∧
          (q : ℝ) ^ (n.factorization q) ≤ (p : ℝ) ^ ((1 : ℝ) / 20) := by
        by_contra h; exact hs (by unfold sInd; rw [if_neg h])
      obtain ⟨q, hq, hPq, h3, hle⟩ := hex
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hn0 : n ≠ 0 := by rintro rfl; simp at hq
      have hqn : q ≤ n := Nat.le_of_mem_primeFactors hq
      have hjn : n.factorization q < q ^ n.factorization q := Nat.lt_pow_self hqp.one_lt
      have hpow : q ^ n.factorization q ≤ n :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n q)
      have hnp' := hnp n hn
      have hq' : q < p + 1 := by omega
      have hj' : n.factorization q < p + 1 := by omega
      refine ⟨(q, n.factorization q), mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2
        ⟨mem_range.2 hq', hqp, hPq⟩, mem_Ico.2 ⟨h3, hj'⟩⟩, hle⟩,
        mem_filter.2 ⟨hn, rfl⟩⟩)
  refine hU.trans ?_
  have hterm0 : ∀ y : ℕ × ℕ, 0 ≤ f y.1 y.2 * K * ((1 : ℝ) / y.1) ^ y.2 := fun y =>
    mul_nonneg (mul_nonneg (hf.nonneg _ _) hK0) (pow_nonneg (by positivity) _)
  calc ∑ y ∈ B, ∑ n ∈ I.filter (fun n => n.factorization y.1 = y.2), mf f n
      ≤ ∑ y ∈ B, f y.1 y.2 * K * ((1 : ℝ) / y.1) ^ y.2 := by
        refine sum_le_sum fun y hy => ?_
        obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
        exact hqj y.1 y.2 (mem_filter.1 (mem_product.1 hy1).1).2.1 hy2
    _ ≤ ∑ y ∈ Qs ×ˢ Ico 3 (p + 1), f y.1 y.2 * K * ((1 : ℝ) / y.1) ^ y.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => hterm0 y)
    _ = K * ∑ q ∈ Qs, ∑ j ∈ Ico 3 (p + 1), f q j * ((1 : ℝ) / q) ^ j := by
        rw [sum_product, mul_sum]; congr 1; ext q; rw [mul_sum]; congr 1; ext j; ring
    _ ≤ K * ∑ q ∈ Qs, 8192 * ((q : ℝ) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun q hq => ?_) hK0
        obtain ⟨-, hqp, hPq⟩ := mem_filter.1 hq
        have hq16 : (16 : ℝ) ≤ q := by linarith
        have hx0 : (0 : ℝ) ≤ 1 / q := by positivity
        have hx : (1 : ℝ) / q ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        calc ∑ j ∈ Ico 3 (p + 1), f q j * ((1 : ℝ) / q) ^ j
            ≤ ∑ j ∈ Ico 3 (p + 1), 4 * ((j + 7).choose 7 : ℝ) * ((1 : ℝ) / q) ^ j :=
              sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
                (hf.le q j (by have := (mem_Ico.1 hj).1; omega)) (pow_nonneg hx0 j)
          _ ≤ 1024 * (2 * ((1 : ℝ) / q)) ^ 3 := geom_choose_le 3 (p + 1) hx0 hx
          _ = 8192 * ((1 : ℝ) / q) * ((q : ℝ) ^ 2)⁻¹ := by
              have : (q : ℝ) ≠ 0 := by linarith
              field_simp; ring
          _ ≤ 8192 * 1 * ((q : ℝ) ^ 2)⁻¹ := by
              gcongr
              rw [div_le_one (by linarith)]; linarith
          _ = 8192 * ((q : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ K * (8192 * (2 / P)) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hsub : Qs ⊆ Ioo ⌊P⌋₊ (p + 1) := by
          intro q hq
          obtain ⟨hqr, -, hPq⟩ := mem_filter.1 hq
          exact mem_Ioo.2 ⟨(Nat.floor_lt hP0.le).2 hPq, mem_range.1 hqr⟩
        calc ∑ q ∈ Qs, ((q : ℝ) ^ 2)⁻¹ ≤ ∑ q ∈ Ioo ⌊P⌋₊ (p + 1), ((q : ℝ) ^ 2)⁻¹ :=
              sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
          _ ≤ 2 / ((⌊P⌋₊ : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
          _ ≤ 2 / P := div_le_div_of_nonneg_left (by norm_num) hP0
              (Nat.lt_floor_add_one P).le
    _ = 32768 * CS / P * (H / Real.log u) := by rw [hK]; ring

/-- (8.6b), (8.7): large cubes, counted with the bound `G(n) ≤ n^{1/500}`. -/
lemma large_part (hf : LocMaj P S f) (hP : (2 : ℝ) ^ 5000 ≤ P) {p : ℕ} (hp1 : 1 ≤ p)
    {X H : ℝ} (hH : 0 ≤ H) (hXH : 0 ≤ X - H) (hX2 : X ≤ p) :
    ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n * (L1ind p n + L2ind p n) ≤
      (p : ℝ) ^ ((1 : ℝ) / 500) * ((2 * H * (p : ℝ) ^ (-((1 : ℝ) / 100)) +
        ((p : ℝ) ^ ((1 : ℝ) / 4) + 1)) +
        ((p : ℝ) ^ ((1 : ℝ) / 4) + 1) * (H / (p : ℝ) ^ ((1 : ℝ) / 2) + 1)) := by
  set u : ℝ := (p : ℝ) with hu
  set I := Ioc ⌊X - H⌋₊ ⌊X⌋₊ with hIdef
  have hu1 : (1 : ℝ) ≤ u := by rw [hu]; exact_mod_cast hp1
  have hu0 : 0 < u := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hI : ∀ n ∈ I, X - H < n ∧ (n : ℝ) ≤ X := fun n hn => mem_Ioc_floor hX0 hn
  have hnp : ∀ n ∈ I, n ≤ p := fun n hn => by
    have h := (hI n hn).2.trans hX2; rw [hu] at h; exact_mod_cast h
  set A : ℝ := u ^ ((1 : ℝ) / 500)
  have hA0 : 0 ≤ A := Real.rpow_nonneg hu0.le _
  have hmfA : ∀ n ∈ I, mf f n ≤ A := by
    intro n hn
    have hn0 : n ≠ 0 := by
      rintro rfl; have := (hI 0 hn).1; simp at this; linarith
    refine (hf.mf_le_rpow hP hn0).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by norm_num))
    rw [hu]; exact_mod_cast hnp n hn
  have hstep1 : ∑ n ∈ I, mf f n * (L1ind p n + L2ind p n) ≤
      A * (∑ n ∈ I, (fun _ => (1 : ℝ)) n * L1ind p n + ∑ n ∈ I, (fun _ => (1 : ℝ)) n * L2ind p n) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun n hn => ?_
    have h0 : 0 ≤ L1ind p n + L2ind p n := add_nonneg (L1ind_nonneg p n) (L2ind_nonneg p n)
    simp only [one_mul]
    exact mul_le_mul_of_nonneg_right (hmfA n hn) h0
  refine hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA0)
  · -- `k ≤ p^{1/4}`
    set K1 := (range (p + 1)).filter (fun k : ℕ => u ^ ((1 : ℝ) / 100) < k ∧ (k : ℝ) ≤ u ^ ((1 : ℝ) / 4))
    refine (sum_ind_le_union I K1 (fun k => I.filter (fun n => k ^ 3 ∣ n)) (fun _ => 1)
      (L1ind p) (fun _ => zero_le_one) (L1ind_nonneg p) (L1ind_le_one p) ?_).trans ?_
    · intro n hn hL
      have hex : ∃ k ∈ range (p + 1), (p : ℝ) ^ ((1 : ℝ) / 100) < k ∧
          (k : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) ∧ k ^ 3 ∣ n := by
        by_contra h; exact hL (by unfold L1ind; rw [if_neg h])
      obtain ⟨k, hk, h1, h2, h3⟩ := hex
      exact ⟨k, mem_filter.2 ⟨hk, h1, h2⟩, mem_filter.2 ⟨hn, h3⟩⟩
    have hK1pos : ∀ k ∈ K1, (1 : ℝ) ≤ k := by
      intro k hk
      have := (mem_filter.1 hk).2.1
      have h0 : (0 : ℝ) < k := lt_of_le_of_lt (Real.rpow_nonneg hu0.le _) this
      have : 0 < k := by exact_mod_cast h0
      exact_mod_cast this
    calc ∑ k ∈ K1, ∑ n ∈ I.filter (fun n => k ^ 3 ∣ n), (1 : ℝ)
        ≤ ∑ k ∈ K1, (H / (k : ℝ) ^ 3 + 1) := by
          refine sum_le_sum fun k hk => ?_
          rw [sum_const, nsmul_eq_mul, mul_one]
          have hk1 := hK1pos k hk
          have hk0 : 0 < k ^ 3 := by
            have : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
            positivity
          have := card_mult_le I hH hI hk0 hnp
          push_cast at this
          exact this
      _ = H * ∑ k ∈ K1, ((k : ℝ) ^ 3)⁻¹ + K1.card := by
          rw [sum_add_distrib, mul_sum]; simp [div_eq_mul_inv]
      _ ≤ H * (u ^ (-((1 : ℝ) / 100)) * 2) + (u ^ ((1 : ℝ) / 4) + 1) := by
          gcongr
          · calc ∑ k ∈ K1, ((k : ℝ) ^ 3)⁻¹ ≤ ∑ k ∈ K1, u ^ (-((1 : ℝ) / 100)) * ((k : ℝ) ^ 2)⁻¹ := by
                  refine sum_le_sum fun k hk => ?_
                  have hk1 := hK1pos k hk
                  have hkb := (mem_filter.1 hk).2.1
                  have h1 : (k : ℝ)⁻¹ ≤ u ^ (-((1 : ℝ) / 100)) := by
                    rw [Real.rpow_neg hu0.le]
                    exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _) hkb.le
                  have e : ((k : ℝ) ^ 3)⁻¹ = (k : ℝ)⁻¹ * ((k : ℝ) ^ 2)⁻¹ := by
                    rw [← mul_inv, ← pow_succ']
                  rw [e]
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = u ^ (-((1 : ℝ) / 100)) * ∑ k ∈ K1, ((k : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
              _ ≤ u ^ (-((1 : ℝ) / 100)) * 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu0.le _)
                  have hsub : K1 ⊆ Ioo 0 (p + 1) := by
                    intro k hk
                    have := hK1pos k hk
                    refine mem_Ioo.2 ⟨by exact_mod_cast (show (0 : ℝ) < k by linarith),
                      mem_range.1 (mem_filter.1 hk).1⟩
                  calc ∑ k ∈ K1, ((k : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Ioo 0 (p + 1), ((k : ℝ) ^ 2)⁻¹ :=
                        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
                    _ ≤ 2 / ((0 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le _ _
                    _ = 2 := by norm_num
          · have hsub : K1 ⊆ range (⌊u ^ ((1 : ℝ) / 4)⌋₊ + 1) := by
              intro k hk
              exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.1 hk).2.2))
            have h1 := card_le_card hsub
            rw [card_range] at h1
            have h2 : ((⌊u ^ ((1 : ℝ) / 4)⌋₊ + 1 : ℕ) : ℝ) ≤ u ^ ((1 : ℝ) / 4) + 1 := by
              push_cast; linarith [Nat.floor_le (Real.rpow_nonneg hu0.le ((1 : ℝ) / 4))]
            exact (Nat.cast_le.2 h1).trans h2
      _ = 2 * H * u ^ (-((1 : ℝ) / 100)) + (u ^ ((1 : ℝ) / 4) + 1) := by ring
  · -- `k > p^{1/4}`
    set T : ℕ → Finset ℕ := fun m =>
      (range (p + 1)).filter (fun k : ℕ => u ^ ((1 : ℝ) / 4) < k ∧ k ^ 3 * m ∈ I)
    set Mr := range (⌊u ^ ((1 : ℝ) / 4)⌋₊ + 1)
    have hB4 : 0 < u ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hu0 _
    refine (sum_ind_le_union I Mr (fun m => (T m).image (fun k => k ^ 3 * m)) (fun _ => 1)
      (L2ind p) (fun _ => zero_le_one) (L2ind_nonneg p) (L2ind_le_one p) ?_).trans ?_
    · intro n hn hL
      have hex : ∃ k ∈ range (p + 1), (p : ℝ) ^ ((1 : ℝ) / 4) < k ∧ k ^ 3 ∣ n := by
        by_contra h; exact hL (by unfold L2ind; rw [if_neg h])
      obtain ⟨k, hk, h1, h3⟩ := hex
      have hneq : k ^ 3 * (n / k ^ 3) = n := Nat.mul_div_cancel' h3
      refine ⟨n / k ^ 3, mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)),
        mem_image.2 ⟨k, mem_filter.2 ⟨hk, h1, by rw [hneq]; exact hn⟩, hneq⟩⟩
      -- `m k³ = n ≤ p` and `k³ > p^{3/4}`
      set m := n / k ^ 3
      have hnu : (n : ℝ) ≤ u := by rw [hu]; exact_mod_cast hnp n hn
      have hc : (u ^ ((1 : ℝ) / 4)) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ hB4.le h1.le 3
      have hu4 : u = u ^ ((1 : ℝ) / 4) * (u ^ ((1 : ℝ) / 4)) ^ 3 := by
        rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      have hmk : (m : ℝ) * (k : ℝ) ^ 3 = n := by
        rw [← hneq]; push_cast; ring
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hc0 : 0 < (u ^ ((1 : ℝ) / 4)) ^ 3 := by positivity
      have : (m : ℝ) * (u ^ ((1 : ℝ) / 4)) ^ 3 ≤ u ^ ((1 : ℝ) / 4) * (u ^ ((1 : ℝ) / 4)) ^ 3 := by
        calc (m : ℝ) * (u ^ ((1 : ℝ) / 4)) ^ 3 ≤ (m : ℝ) * (k : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left hc hm0
          _ ≤ u := by rw [hmk]; exact hnu
          _ = _ := hu4
      exact le_of_mul_le_mul_right this hc0
    calc ∑ m ∈ Mr, ∑ n ∈ (T m).image (fun k => k ^ 3 * m), (1 : ℝ)
        ≤ ∑ m ∈ Mr, (H / u ^ ((1 : ℝ) / 2) + 1) := by
          refine sum_le_sum fun m _ => ?_
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact (Nat.cast_le.2 card_image_le).trans (card_cube_m_le I hH hXH hI hp1 m)
      _ = (Mr.card : ℝ) * (H / u ^ ((1 : ℝ) / 2) + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (u ^ ((1 : ℝ) / 4) + 1) * (H / u ^ ((1 : ℝ) / 2) + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [card_range]; push_cast
          linarith [Nat.floor_le hB4.le]

/-- The final real inequality: the large-cube count is `≤ 8 H p^{-1/125}`. -/
lemma large_final {u θ : ℝ} (hu1 : 1 ≤ u) (hθ : 8 / 25 ≤ θ) :
    u ^ ((1 : ℝ) / 500) * ((2 * u ^ θ * u ^ (-((1 : ℝ) / 100)) + (u ^ ((1 : ℝ) / 4) + 1)) +
        (u ^ ((1 : ℝ) / 4) + 1) * (u ^ θ / u ^ ((1 : ℝ) / 2) + 1)) ≤
      8 * u ^ θ * u ^ (-((1 : ℝ) / 125)) := by
  have hu0 : 0 < u := by linarith
  set A := u ^ ((1 : ℝ) / 500)
  set B := u ^ ((1 : ℝ) / 4)
  set H := u ^ θ
  set w := u ^ (-((1 : ℝ) / 125))
  set s := u ^ ((1 : ℝ) / 2)
  have hA0 : 0 ≤ A := Real.rpow_nonneg hu0.le _
  have hH0 : 0 ≤ H := Real.rpow_nonneg hu0.le _
  have hs0 : 0 < s := Real.rpow_pos_of_pos hu0 _
  have hB1 : 1 ≤ B := Real.one_le_rpow hu1 (by norm_num)
  have F1 : A * u ^ (-((1 : ℝ) / 100)) = w := by
    simp only [A, w]; rw [← Real.rpow_add hu0]; norm_num
  have F2 : A * B ≤ H * w := by
    simp only [A, B, H, w]
    rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
  have F3 : A * B / s ≤ w := by
    simp only [A, B, s, w]
    rw [← Real.rpow_add hu0, ← Real.rpow_sub hu0]
    exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
  have hAB : A * (B + 1) ≤ 2 * (H * w) := by nlinarith
  have hw0 : 0 ≤ w := Real.rpow_nonneg hu0.le _
  calc A * ((2 * H * u ^ (-((1 : ℝ) / 100)) + (B + 1)) + (B + 1) * (H / s + 1))
      = 2 * H * (A * u ^ (-((1 : ℝ) / 100))) + A * (B + 1) +
          A * (B + 1) * (H / s) + A * (B + 1) := by ring
    _ ≤ 2 * H * w + 2 * (H * w) + 2 * (H * w) + 2 * (H * w) := by
        rw [F1]
        have h3 : A * (B + 1) * (H / s) ≤ 2 * (H * w) := by
          have e : A * (B + 1) * (H / s) ≤ 2 * (A * B / s) * H := by
            have : A * (B + 1) ≤ 2 * (A * B) := by nlinarith
            calc A * (B + 1) * (H / s) ≤ 2 * (A * B) * (H / s) :=
                  mul_le_mul_of_nonneg_right this (div_nonneg hH0 hs0.le)
              _ = 2 * (A * B / s) * H := by ring
          nlinarith
        linarith
    _ = 8 * H * w := by ring

/-- Lemma 8.1 (8.6): for a local majorant `f` with `P` large, on the intervals `(X - p^θ, X]` of
(8.5) the integers divisible by the cube of a prime `> P` carry `∑ mf f n ≤ η p^θ / log p`. -/
lemma cubes_interval (hSh : ShiuBound) : ∀ η : ℝ, 0 < η → ∃ N : ℝ, ∀ (P : ℝ) (S : ℕ → Prop)
    (f : ℕ → ℕ → ℝ), N ≤ P → LocMaj P S f → ∀ p : ℕ, N ≤ (p : ℝ) →
    ∀ θ : ℝ, (θ = θ₁ ∨ θ = θ₂) → ∀ X : ℝ, (p : ℝ) / 2 ≤ X - (p : ℝ) ^ θ → X ≤ p →
      ∑ n ∈ Ioc ⌊X - (p : ℝ) ^ θ⌋₊ ⌊X⌋₊, mf f n * cubeInd P n ≤ η * (p : ℝ) ^ θ / Real.log p := by
  intro η hη
  obtain ⟨CS, X₀, hCS, hX₀, hshiu⟩ := shiu_maj hSh
  have E1 : ∀ᶠ u : ℝ in Filter.atTop, X₀ ≤ u ^ ((19 : ℝ) / 20) / 2 := by
    have := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).eventually_ge_atTop (2 * X₀)
    filter_upwards [this] with u hu; linarith
  have E2 : ∀ᶠ u : ℝ in Filter.atTop, 2 ≤ u ^ ((9 : ℝ) / 20) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 20)).eventually_ge_atTop 2
  have E3 := eventually_log_le ((1 : ℝ) / 125) (η / 16) (by norm_num) (by positivity)
  have E4 : ∀ᶠ u : ℝ in Filter.atTop, (2 : ℝ) ≤ u := Filter.eventually_ge_atTop 2
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (E1.and (E2.and (E3.and E4)))
  refine ⟨max (max N₁ ((2 : ℝ) ^ 5000)) (65536 * CS / η + 1), ?_⟩
  intro P S f hNP hf p hNp θ hθ X hX1 hX2
  have hP5000 : (2 : ℝ) ^ 5000 ≤ P := (le_max_right _ _).trans ((le_max_left _ _).trans hNP)
  have hP16 : (16 : ℝ) ≤ P := le_trans (by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    hP5000
  have hPCS : 65536 * CS / η + 1 ≤ P := (le_max_right _ _).trans hNP
  obtain ⟨h1, h2, h3, h4⟩ := hN₁ (p : ℝ) ((le_max_left _ _).trans ((le_max_left _ _).trans hNp))
  set u : ℝ := (p : ℝ) with hu
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hp1 : 1 ≤ p := by have h := hu1; rw [hu] at h; exact_mod_cast h
  have hlog : 0 < Real.log u := Real.log_pos (by linarith)
  have hθ' : 8 / 25 ≤ θ := by rcases hθ with rfl | rfl <;> norm_num [θ₁, θ₂]
  set H := u ^ θ with hH
  have hH0 : 0 < H := Real.rpow_pos_of_pos (by linarith) θ
  have hXH : 0 ≤ X - H := by linarith
  have hX0 : 0 ≤ X := by linarith
  -- pointwise splitting
  have hsplit : ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n * cubeInd P n ≤
      ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n * sInd P p n +
        ∑ n ∈ Ioc ⌊X - H⌋₊ ⌊X⌋₊, mf f n * (L1ind p n + L2ind p n) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hn2⟩ := mem_Ioc_floor hX0 hn
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn1; linarith
    have hnp : n ≤ p := by have h := hn2.trans hX2; rw [hu] at h; exact_mod_cast h
    have := cubeInd_le_split P hn0 hnp
    have hm := mf_nonneg hf.nonneg n
    nlinarith
  refine hsplit.trans ?_
  have hS := small_part hCS (fun X H hX hH1 hH2 => hshiu P S f hf X H hX hH1 hH2) hf hP16 hu1
    h1 h2 hlog hθ' hX1 hX2
  have hL := (large_part hf hP5000 hp1 hH0.le hXH hX2).trans (large_final hu1 hθ')
  -- `32768 CS / P ≤ η / 2`
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hP16
  rw [← hu] at hS hL
  have hS' : 32768 * CS / P * (H / Real.log u) ≤ η / 2 * (H / Real.log u) := by
    refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hH0.le hlog.le)
    rw [div_le_iff₀ hP0]
    have : 65536 * CS / η * η = 65536 * CS := div_mul_cancel₀ _ hη.ne'
    nlinarith
  -- `8 H p^{-1/125} ≤ (η/2) H / log p`
  have hL' : 8 * H * u ^ (-((1 : ℝ) / 125)) ≤ η / 2 * (H / Real.log u) := by
    have hw : u ^ (-((1 : ℝ) / 125)) * u ^ ((1 : ℝ) / 125) = 1 := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hw0 : 0 ≤ u ^ (-((1 : ℝ) / 125)) := Real.rpow_nonneg (by linarith) _
    rw [mul_div_assoc', le_div_iff₀ hlog]
    calc 8 * H * u ^ (-((1 : ℝ) / 125)) * Real.log u
        ≤ 8 * H * u ^ (-((1 : ℝ) / 125)) * (η / 16 * u ^ ((1 : ℝ) / 125)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = η / 2 * H * (u ^ (-((1 : ℝ) / 125)) * u ^ ((1 : ℝ) / 125)) := by ring
      _ = η / 2 * H := by rw [hw, mul_one]
  calc _ ≤ 32768 * CS / P * (H / Real.log u) + 8 * H * u ^ (-((1 : ℝ) / 125)) := add_le_add hS hL
    _ ≤ η / 2 * (H / Real.log u) + η / 2 * (H / Real.log u) := add_le_add hS' hL'
    _ = η * H / Real.log u := by ring

end ChangeAux
end SF
