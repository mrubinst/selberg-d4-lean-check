module

public import SelbergOrthogonality.EulerProduct

@[expose] public section

/-! # A degree 25 example with bounded prime diagonal -/

noncomputable section
open Real Filter Finset
namespace Selberg

structure BoundedExample (a : Coeff) : Prop where
  data : ∃ (q : ℝ) (hq : 0 < q), (arch Mode.small.k_pos hq).degree = 25 ∧
    Constructed .small hq a ∧ AbsoluteProduct a (continuation a Mode.small.k q) (3/5)
  nontrivial : a ≠ 1
  bound : ∀ n, ‖a n‖ ≤ 1
  prime_sum : (∑' p : Nat.Primes, ‖a p.val‖ / (p.val:ℝ)^(3/5:ℝ)) ≤ 1/8
  diagonal : ∀ x : ℝ, diag a x ≤ 1/8

theorem small_prescription : Prescription .small 0 := by
  intro p _
  rw [Pi.zero_apply,abs_zero]
  exact mul_nonneg (Mode.small.cap_nonneg _) (by positivity)

theorem small_decay {Y : ℝ} (hY : exp 1 ≤ Y) {w : Space → ℝ}
    (hw : Within (Mode.small.allowance Y) w) (n : ℕ) :
    ‖coefficients (localValue Y 0 w) n‖ ≤ (n:ℝ)^(-Mode.small.σ) := by
  unfold coefficients
  by_cases hn : Squarefree n
  · rw [extend_eq _ hn,norm_prod]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (p:ℝ)^(-Mode.small.σ) := by
        apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro p hp
        rw [Complex.norm_real,Real.norm_eq_abs]
        by_cases hy : Y ≤ (p:ℝ)
        · apply (small_prescription.cap hw (Nat.prime_of_mem_primeFactors hp)).trans
          apply mul_le_of_le_one_left (by positivity)
          unfold Mode.cap
          split
          · simp
          · exact ordinary_le_one (hY.trans hy)
        · rw [localValue,ite_eq_right hy,abs_zero]; positivity
      _ = _ := by
        rw [finsetProd_rpow _ _ (fun _ _ => by positivity),← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hn]
  · rw [extend_zero _ hn,norm_zero]; positivity

def smallMajorant (n : ℕ) := (n:ℝ) ^ (-Mode.small.σ - 3/5)

theorem small_summable : Summable smallMajorant :=
  Real.summable_nat_rpow.mpr (by norm_num [Mode.σ])

theorem PrimeError.bounded (h : PrimeError) : ∃ a, BoundedExample a := by
  obtain ⟨Y,ho,hY,ht⟩ := ((h.construct .small).and
    ((eventually_ge_atTop (exp 1)).and (tail_small small_summable
      (fun n => by unfold smallMajorant; positivity) (by norm_num : (0:ℝ) < 1/8)))).exists
  obtain ⟨q,hq,hc⟩ := ho
  obtain ⟨w,hw,ha⟩ := hc _ small_prescription
  let a := coefficients (localValue Y 0 w)
  have han (n : ℕ) : ‖a n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    exact (small_decay hY hw n).trans (rpow_le_one_of_one_le_of_nonpos
      (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)) (neg_nonpos.mpr Mode.small.σ_nonneg))
  let f (n : ℕ) := ‖a n‖ / (n:ℝ)^(3/5:ℝ)
  have hle (n : ℕ) : f n ≤ smallMajorant n := by
    unfold f smallMajorant
    by_cases hn : n = 0
    · rw [hn]; simp; positivity
    rw [rpow_sub (by positivity : 0 < (n:ℝ))]
    exact div_le_div_of_nonneg_right (small_decay hY hw n) (by positivity)
  have hs : Summable f := small_summable.of_nonneg_of_le (fun n => by unfold f; positivity) hle
  have hfin (s : Finset ℕ) (hp : ∀ n ∈ s, n.Prime) : ∑ n ∈ s, f n ≤ 1/8 := by
    let u := s.filter (fun n : ℕ => Y ≤ (n:ℝ))
    have he : ∑ n ∈ s, f n = ∑ n ∈ u, f n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnu
      have hy : ¬Y ≤ (n:ℝ) := fun hh => hnu (mem_filter.mpr ⟨hn,hh⟩)
      simp [f,a,coefficients,extend_prime _ (hp n hn),localValue,hy]
    rw [he]
    exact (sum_le_sum (fun n _ => hle n)).trans (ht u fun _ hn => (mem_filter.mp hn).2)
  refine ⟨a,⟨q,hq,by norm_num [Mode.k],ha,ha.product (by norm_num) hs⟩,ha.ne_one,han,?_,?_⟩
  · apply Real.tsum_le_of_sum_le (fun _ => by positivity)
    intro s
    have hh := hfin (s.image Subtype.val) (by
      intro n hn
      obtain ⟨p,_,rfl⟩ := mem_image.mp hn
      exact p.property)
    exact (sum_image (s := s) (f := f) (g := fun p : Nat.Primes => p.val)
      (fun _ _ _ _ h => Subtype.ext h)).symm.le.trans hh
  · intro x
    apply le_trans _ (hfin (primesTo x) fun p hp => (mem_primesTo.mp hp).1)
    apply sum_le_sum
    intro p hp
    have hpr := (mem_primesTo.mp hp).1
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    apply le_trans (div_le_div_of_nonneg_right (show ‖a p‖^2 ≤ ‖a p‖ by
      rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) (han p)) hp0.le)
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    exact rpow_le_self_of_one_le (Nat.one_le_cast.mpr hpr.one_le) (by norm_num)

end Selberg
