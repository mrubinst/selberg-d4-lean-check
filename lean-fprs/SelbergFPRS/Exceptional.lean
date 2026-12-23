import SelbergFPRS.Params
import SelbergFPRS.Inputs
import SelbergFPRS.Exceptional.Pointwise
import Main

/-!
# The exceptional set (Lemma 4.1)

Module **Exceptional**. From Selberg's mean square (2.2), hypothesis `SelbergMeanSquare` (which is
conditional on RH; RH is `riemannHypothesis` from `import Main`, Sernau's Lean proof), the
non-ordinary points of `[X, 2X]` have measure `O(X^{0.682})` and there are `O(X^{0.682})` such
integers.

Proof (as in the paper, with cruder constants): cover `[X, 2X]` by the `1000` intervals
`[Z_k, 1.001 Z_k]`, `Z_k = X (1 + k/1000)`. On `[Z, 1.001 Z]`, with `ϖ = 0.997 Z^{θ₁}/Z`, an
exceptional `x` gives a unit interval of `u'` with `|ψ(u'+ϖu') - ψ(u') - ϖu'| ≥ 0.003 ϖ Z`
(`Exc.pointwise`); Chebyshev's inequality on (2.2) bounds the measure of such `u'` by
`≪ log² Z / ϖ ≪ Z^{17/25} log² Z ≤ Z^{341/500}`. Real points: the first window's failures lie in
that set, the second window's are mapped into it by the expanding map `x ↦ x + 100 x^{θ₁}`.
Integers: distinct integers give disjoint unit intervals.
-/

noncomputable section
open Real Filter MeasureTheory

namespace SF

namespace Exc

lemma natCast_le_of_le_ofReal {n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : (n : ENNReal) ≤ ENNReal.ofReal b) : (n : ℝ) ≤ b := by
  rw [← ENNReal.ofReal_natCast] at h
  exact (ENNReal.ofReal_le_ofReal_iff hb).mp h

/-- Lemma 4.1 on one interval `[Z, 1.001 Z]`. -/
lemma per_Z (hS : SelbergMeanSquare) : ∃ K Z₀ : ℝ, 0 < K ∧ ∀ Z : ℝ, Z₀ ≤ Z →
    volume ({x : ℝ | ¬ ordinary x} ∩ Set.Icc Z (1001 / 1000 * Z)) ≤
      ENNReal.ofReal (K * Z ^ (341 / 500 : ℝ)) ∧
    (((Finset.Icc ⌈Z⌉₊ ⌊1001 / 1000 * Z⌋₊).filter fun n : ℕ => ¬ ordinary n).card : ℝ) ≤
      K * Z ^ (341 / 500 : ℝ) := by
  obtain ⟨C, hC⟩ := hS riemannHypothesis
  set C₁ := max C 1 with hC₁
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨Z₀, hZ₀⟩ := Filter.eventually_atTop.mp good_eventually
  set K' := C₁ / ((3 / 1000) ^ 2 * (997 / 1000)) with hK'
  have hK'0 : 0 < K' := by positivity
  refine ⟨2 * K', Z₀, by positivity, fun Z hZ => ?_⟩
  have hG := hZ₀ Z hZ
  have hθ0 : (0 : ℝ) ≤ θ₁ := by norm_num [θ₁]
  have hZ0 : 0 < Z := by linarith [hG.two_le]
  set t := Z ^ θ₁ with ht
  have ht2 : 2 ≤ t := hG.t_ge
  have hsmall : 200 * t + 1 ≤ Z / 1000 := hG.small
  set ϖ := varpi Z with hϖdef
  have hϖ : ϖ = 997 / 1000 * t / Z := rfl
  have hϖZ : ϖ * Z = 997 / 1000 * t := by rw [hϖ]; field_simp
  have hϖ0 : 0 ≤ ϖ := by rw [hϖ]; positivity
  have hϖ1 : ϖ ≤ 1 := by rw [hϖ, div_le_one hZ0]; linarith
  have hϖinv : Z⁻¹ ≤ ϖ := by
    rw [hϖ, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hZ0.le
  -- (2.2) with the constant `C₁ = max C 1`
  have hsel := hC Z hG.two_le ϖ hϖinv hϖ1
  have hsel' : ∫ u in Z..(2 * Z), (psi (u + ϖ * u) - psi u - ϖ * u) ^ 2 ≤
      C₁ * ϖ * Z ^ 2 * Real.log Z ^ 2 :=
    hsel.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 1) hϖ0) (sq_nonneg Z)) (sq_nonneg _))
  -- Chebyshev's inequality
  set ε := (3 / 1000 * ϖ * Z) ^ 2 with hε
  have hc : 3 / 1000 * ϖ * Z = 3 / 1000 * (997 / 1000 * t) := by rw [mul_assoc, hϖZ]
  have hε0 : 0 < ε := by rw [hε, hc]; positivity
  set S := {u | u ∈ Set.Icc Z (2 * Z) ∧ ε ≤ (psi (u + ϖ * u) - psi u - ϖ * u) ^ 2} with hSdef
  have hSvol : volume S ≤ ENNReal.ofReal (C₁ * ϖ * Z ^ 2 * Real.log Z ^ 2 / ε) :=
    volume_bad_le Z ϖ ε _ hZ0.le hϖ0 hϖ1 hε0 hsel'
  -- `log² Z / ϖ ≪ Z^{17/25} log² Z ≤ Z^{341/500}`
  have hw : Z / t = Z ^ (17 / 25 : ℝ) := by
    rw [show (17 / 25 : ℝ) = 1 - 8 / 25 by norm_num, Real.rpow_sub hZ0, Real.rpow_one]
    rfl
  have hbound : C₁ * ϖ * Z ^ 2 * Real.log Z ^ 2 / ε ≤ K' * Z ^ (341 / 500 : ℝ) := by
    have e1 : C₁ * ϖ * Z ^ 2 * Real.log Z ^ 2 / ε = K' * ((Z / t) * Real.log Z ^ 2) := by
      rw [hε, hc, hK']
      have : C₁ * ϖ * Z ^ 2 * Real.log Z ^ 2 = C₁ * (997 / 1000 * t) * Z * Real.log Z ^ 2 := by
        rw [← hϖZ]; ring
      rw [this]
      field_simp
    rw [e1, hw]
    apply mul_le_mul_of_nonneg_left _ hK'0.le
    calc Z ^ (17 / 25 : ℝ) * Real.log Z ^ 2 ≤ Z ^ (17 / 25 : ℝ) * Z ^ (1 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_left hG.log_sq (by positivity)
      _ = Z ^ (341 / 500 : ℝ) := by rw [← Real.rpow_add hZ0]; norm_num
  have hSvol' : volume S ≤ ENNReal.ofReal (K' * Z ^ (341 / 500 : ℝ)) :=
    hSvol.trans (ENNReal.ofReal_le_ofReal hbound)
  have hB0 : 0 ≤ K' * Z ^ (341 / 500 : ℝ) := by positivity
  -- the two kinds of exceptional points
  have hmemS : ∀ {x u u' : ℝ}, Z ≤ x → x ≤ 1001 / 1000 * Z → (u = x ∨ u = x + 100 * x ^ θ₁) →
      (primeCountIn u (x ^ θ₁) : ℝ) < 99 / 100 * x ^ θ₁ / Real.log x → u ≤ u' → u' ≤ u + 1 →
      u' ∈ S := by
    intro x u u' h1 h2 h3 h4 h5 h6
    exact pointwise hG h1 h2 h3 h4 h5 h6
  set g : ℝ → ℝ := fun x => x + 100 * x ^ θ₁ with hg
  have gexp : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y - x ≤ g y - g x := by
    intro x y hx hxy
    have := Real.rpow_le_rpow hx hxy hθ0
    simp only [hg]
    linarith
  set A1 := {x : ℝ | x ∈ Set.Icc Z (1001 / 1000 * Z) ∧
    (primeCountIn x (x ^ θ₁) : ℝ) < 99 / 100 * x ^ θ₁ / Real.log x}
  set A2 := {x : ℝ | x ∈ Set.Icc Z (1001 / 1000 * Z) ∧
    (primeCountIn (x + 100 * x ^ θ₁) (x ^ θ₁) : ℝ) < 99 / 100 * x ^ θ₁ / Real.log x}
  have hE : {x : ℝ | ¬ ordinary x} ∩ Set.Icc Z (1001 / 1000 * Z) ⊆ A1 ∪ A2 := by
    rintro x ⟨hx, hxI⟩
    simp only [Set.mem_ofPred_eq, ordinary, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact Or.inl ⟨hxI, h⟩
    · exact Or.inr ⟨hxI, h⟩
  have hA1 : A1 ⊆ S := fun x hx =>
    hmemS hx.1.1 hx.1.2 (Or.inl rfl) hx.2 le_rfl (by linarith)
  have hA2 : g '' A2 ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmemS hx.1.1 hx.1.2 (Or.inr rfl) hx.2 le_rfl (by linarith)
  have hA2vol : volume A2 ≤ volume (g '' A2) := by
    apply volume_le_image A2 g
    intro x hx y hy
    have hx0 : 0 ≤ x := by linarith [hx.1.1]
    have hy0 : 0 ≤ y := by linarith [hy.1.1]
    rcases le_total x y with hxy | hxy
    · have := gexp x y hx0 hxy
      rw [abs_sub_comm x y, abs_sub_comm (g x) (g y), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      exact this
    · have := gexp y x hy0 hxy
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact this
  constructor
  · -- the measure
    calc volume ({x : ℝ | ¬ ordinary x} ∩ Set.Icc Z (1001 / 1000 * Z))
        ≤ volume (A1 ∪ A2) := measure_mono hE
      _ ≤ volume A1 + volume A2 := measure_union_le _ _
      _ ≤ volume S + volume S := add_le_add (measure_mono hA1) (hA2vol.trans (measure_mono hA2))
      _ ≤ ENNReal.ofReal (K' * Z ^ (341 / 500 : ℝ)) + ENNReal.ofReal (K' * Z ^ (341 / 500 : ℝ)) :=
          add_le_add hSvol' hSvol'
      _ = ENNReal.ofReal (2 * K' * Z ^ (341 / 500 : ℝ)) := by
          rw [← ENNReal.ofReal_add hB0 hB0]; ring_nf
  · -- the integers
    set I := Finset.Icc ⌈Z⌉₊ ⌊1001 / 1000 * Z⌋₊
    have hmemI : ∀ n ∈ I, Z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1001 / 1000 * Z := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨Nat.ceil_le.mp hn.1, (Nat.le_floor_iff (by positivity)).mp hn.2⟩
    set N := I.filter fun n : ℕ => ¬ ordinary n
    set N1 := N.filter fun n : ℕ =>
      (primeCountIn n ((n : ℝ) ^ θ₁) : ℝ) < 99 / 100 * (n : ℝ) ^ θ₁ / Real.log n
    set N2 := N.filter fun n : ℕ =>
      (primeCountIn (n + 100 * (n : ℝ) ^ θ₁) ((n : ℝ) ^ θ₁) : ℝ) <
        99 / 100 * (n : ℝ) ^ θ₁ / Real.log n
    have hN : N ⊆ N1 ∪ N2 := by
      intro n hn
      have hn' := (Finset.mem_filter.mp hn).2
      simp only [ordinary, not_and_or, not_le] at hn'
      rw [Finset.mem_union]
      rcases hn' with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hn, h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hn, h⟩)
    have hNI : ∀ n ∈ N, Z ≤ (n : ℝ) ∧ (n : ℝ) ≤ 1001 / 1000 * Z :=
      fun n hn => hmemI n (Finset.mem_filter.mp hn).1
    have hN1 : (N1.card : ENNReal) ≤ volume S := by
      apply card_le_volume N1 (fun n => (n : ℝ)) _ S
      · intro n hn u' hu'
        have hnN := (Finset.mem_filter.mp hn)
        exact hmemS (hNI n hnN.1).1 (hNI n hnN.1).2 (Or.inl rfl) hnN.2 hu'.1 hu'.2.le
      · intro m n hmn
        have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
        exact this
    have hN2 : (N2.card : ENNReal) ≤ volume S := by
      apply card_le_volume N2 (fun n => g n) _ S
      · intro n hn u' hu'
        have hnN := (Finset.mem_filter.mp hn)
        exact hmemS (hNI n hnN.1).1 (hNI n hnN.1).2 (Or.inr rfl) hnN.2 hu'.1 hu'.2.le
      · intro m n hmn
        have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
        have := gexp m n (Nat.cast_nonneg m) (by linarith)
        linarith
    have c1 := natCast_le_of_le_ofReal hB0 (hN1.trans hSvol')
    have c2 := natCast_le_of_le_ofReal hB0 (hN2.trans hSvol')
    have c3 : (N.card : ℝ) ≤ N1.card + N2.card := by
      exact_mod_cast (Finset.card_le_card hN).trans (Finset.card_union_le _ _)
    linarith

/-- The left endpoints `Z_k = X (1 + k/1000)` of the cover. -/
def Zk (X : ℝ) (k : ℕ) : ℝ := X * (1 + (k : ℝ) / 1000)

/-- The cover of `[X, 2X]` by the intervals `[Z_k, 1.001 Z_k]`, `k < 1000`. -/
lemma cover (X x : ℝ) (hX : 0 < X) (h1 : X ≤ x) (h2 : x ≤ 2 * X) :
    ∃ k, k < 1000 ∧ Zk X k ≤ x ∧ x ≤ 1001 / 1000 * Zk X k := by
  unfold Zk
  set s := 1000 * (x / X - 1) with hs
  have hs0 : 0 ≤ s := by
    have : 1 ≤ x / X := (one_le_div hX).mpr h1
    rw [hs]; linarith
  have hxs : x = X * (1 + s / 1000) := by rw [hs]; field_simp; ring
  by_cases hk : ⌊s⌋₊ < 1000
  · refine ⟨⌊s⌋₊, hk, ?_, ?_⟩
    · rw [hxs]
      have := Nat.floor_le hs0
      exact mul_le_mul_of_nonneg_left (by linarith) hX.le
    · have h3 := Nat.lt_floor_add_one s
      have h4 : (0 : ℝ) ≤ ⌊s⌋₊ := Nat.cast_nonneg _
      rw [hxs]
      have : 1 + s / 1000 ≤ 1001 / 1000 * (1 + (⌊s⌋₊ : ℝ) / 1000) := by linarith
      calc X * (1 + s / 1000) ≤ X * (1001 / 1000 * (1 + (⌊s⌋₊ : ℝ) / 1000)) :=
            mul_le_mul_of_nonneg_left this hX.le
        _ = _ := by ring
  · refine ⟨999, by norm_num, ?_, ?_⟩
    · have h3 : (1000 : ℝ) ≤ s := by
        have : 1000 ≤ ⌊s⌋₊ := by omega
        exact (Nat.le_floor_iff hs0).mp this |> fun h => by exact_mod_cast h
      rw [hxs]
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) hX.le
    · push_cast
      linarith

/-- The integer version of `cover`. -/
lemma cover_nat (X : ℝ) (hX : 0 < X) (n : ℕ) (hn : n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) :
    ∃ k, k < 1000 ∧ n ∈ Finset.Icc ⌈Zk X k⌉₊ ⌊1001 / 1000 * Zk X k⌋₊ := by
  rw [Finset.mem_Icc] at hn
  have h1 : X ≤ n := Nat.ceil_le.mp hn.1
  have h2 : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).mp hn.2
  obtain ⟨k, hk, hk1, hk2⟩ := cover X n hX h1 h2
  have hZ : 0 ≤ Zk X k := by
    unfold Zk
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity
  exact ⟨k, hk, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hk1, (Nat.le_floor_iff (by positivity)).mpr hk2⟩⟩

end Exc

/-- Lemma 4.1. -/
theorem exceptional (hS : SelbergMeanSquare) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      volume ({x : ℝ | ¬ ordinary x} ∩ Set.Icc X (2 * X)) ≤ ENNReal.ofReal (C * X ^ (341 / 500 : ℝ)) ∧
      (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun n : ℕ => ¬ ordinary n).card : ℝ) ≤
        C * X ^ (341 / 500 : ℝ) := by
  obtain ⟨K, Z₀, hK, hZ⟩ := Exc.per_Z hS
  refine ⟨2000 * K, max Z₀ 1, by positivity, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_of_max_le_right hX
  have hX0 : 0 < X := by linarith
  set Zk : ℕ → ℝ := Exc.Zk X with hZk
  have hZk1 : ∀ k, X ≤ Zk k := by
    intro k
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [hZk, Exc.Zk]
    nlinarith
  have hZkZ₀ : ∀ k, Z₀ ≤ Zk k := fun k => (le_of_max_le_left hX).trans (hZk1 k)
  have hZk2 : ∀ k ∈ Finset.range 1000, Zk k ^ (341 / 500 : ℝ) ≤ 2 * X ^ (341 / 500 : ℝ) := by
    intro k hk
    have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast (Finset.mem_range.mp hk).le
    have hle : Zk k ≤ 2 * X := by
      simp only [hZk, Exc.Zk]
      nlinarith
    calc Zk k ^ (341 / 500 : ℝ) ≤ (2 * X) ^ (341 / 500 : ℝ) :=
          Real.rpow_le_rpow (by linarith [hZk1 k]) hle (by norm_num)
      _ = (2 : ℝ) ^ (341 / 500 : ℝ) * X ^ (341 / 500 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * X ^ (341 / 500 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
            (by positivity)
      _ = 2 * X ^ (341 / 500 : ℝ) := by rw [Real.rpow_one]
  have hnonneg : ∀ k, 0 ≤ K * Zk k ^ (341 / 500 : ℝ) :=
    fun k => mul_nonneg hK.le (Real.rpow_nonneg (by linarith [hZk1 k]) _)
  have hsum : ∑ k ∈ Finset.range 1000, K * Zk k ^ (341 / 500 : ℝ) ≤
      2000 * K * X ^ (341 / 500 : ℝ) := by
    calc ∑ k ∈ Finset.range 1000, K * Zk k ^ (341 / 500 : ℝ)
        ≤ ∑ k ∈ Finset.range 1000, K * (2 * X ^ (341 / 500 : ℝ)) :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hZk2 k hk) hK.le
      _ = 2000 * K * X ^ (341 / 500 : ℝ) := by simp; ring
  constructor
  · calc volume ({x : ℝ | ¬ ordinary x} ∩ Set.Icc X (2 * X))
        ≤ volume (⋃ k ∈ Finset.range 1000,
            {x : ℝ | ¬ ordinary x} ∩ Set.Icc (Zk k) (1001 / 1000 * Zk k)) := by
          apply measure_mono
          rintro x ⟨hx, hxI⟩
          obtain ⟨k, hk, h1, h2⟩ := Exc.cover X x hX0 hxI.1 hxI.2
          exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) ⟨hx, h1, h2⟩
      _ ≤ ∑ k ∈ Finset.range 1000,
            volume ({x : ℝ | ¬ ordinary x} ∩ Set.Icc (Zk k) (1001 / 1000 * Zk k)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range 1000, ENNReal.ofReal (K * Zk k ^ (341 / 500 : ℝ)) :=
          Finset.sum_le_sum fun k _ => (hZ (Zk k) (hZkZ₀ k)).1
      _ = ENNReal.ofReal (∑ k ∈ Finset.range 1000, K * Zk k ^ (341 / 500 : ℝ)) :=
          (ENNReal.ofReal_sum_of_nonneg fun k _ => hnonneg k).symm
      _ ≤ ENNReal.ofReal (2000 * K * X ^ (341 / 500 : ℝ)) := ENNReal.ofReal_le_ofReal hsum
  · have hsub : ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun n : ℕ => ¬ ordinary n) ⊆
        (Finset.range 1000).biUnion fun k =>
          (Finset.Icc ⌈Zk k⌉₊ ⌊1001 / 1000 * Zk k⌋₊).filter fun n : ℕ => ¬ ordinary n := by
      intro n hn
      rw [Finset.mem_filter] at hn
      have hc := Exc.cover_nat X hX0 n hn.1
      rw [Finset.mem_biUnion]
      exact ⟨hc.choose, Finset.mem_range.mpr hc.choose_spec.1,
        Finset.mem_filter.mpr ⟨hc.choose_spec.2, hn.2⟩⟩
    calc (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun n : ℕ => ¬ ordinary n).card : ℝ)
        ≤ (((Finset.range 1000).biUnion fun k =>
            (Finset.Icc ⌈Zk k⌉₊ ⌊1001 / 1000 * Zk k⌋₊).filter fun n : ℕ => ¬ ordinary n).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range 1000,
            (((Finset.Icc ⌈Zk k⌉₊ ⌊1001 / 1000 * Zk k⌋₊).filter fun n : ℕ => ¬ ordinary n).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range 1000, K * Zk k ^ (341 / 500 : ℝ) :=
          Finset.sum_le_sum fun k _ => (hZ (Zk k) (hZkZ₀ k)).2
      _ ≤ 2000 * K * X ^ (341 / 500 : ℝ) := hsum

end SF
