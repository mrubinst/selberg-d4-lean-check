module

public import SelbergOrthogonality.EulerProduct

@[expose] public section

/-! # Multiplicative completion of prescribed prime-power coefficients -/

noncomputable section
open Real Finset
namespace Selberg

def complete (c : ℕ → ℕ → ℂ) : Coeff where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, c p (n.factorization p)
  map_zero' := by simp

theorem complete_apply (c : ℕ → ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    complete c n = ∏ p ∈ n.primeFactors, c p (n.factorization p) := by
  change (if n = 0 then _ else _) = _
  rw [ite_eq_right hn]

theorem complete_mult (c : ℕ → ℕ → ℂ) : (complete c).IsMultiplicative := by
  constructor
  · simp [complete_apply c one_ne_zero]
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [complete_apply c (mul_ne_zero hm hn),complete_apply c hm,complete_apply c hn,
    Nat.primeFactors_mul hm hn,prod_union h.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have he : n.factorization p = 0 := by
      by_contra he
      exact disjoint_left.mp h.disjoint_primeFactors hp
        (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr he)
    rw [Nat.factorization_mul_apply_of_coprime h,he,add_zero]
  · apply prod_congr rfl
    intro p hp
    have he : m.factorization p = 0 := by
      by_contra he
      exact disjoint_left.mp h.disjoint_primeFactors
        (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr he) hp
    rw [Nat.factorization_mul_apply_of_coprime h,he,zero_add]

theorem complete_pp {c : ℕ → ℕ → ℂ} {p : ℕ} (hp : p.Prime) (hc : c p 0 = 1) (j : ℕ) :
    complete c (p^j) = c p j := by
  by_cases hj : j = 0
  · rw [hj,pow_zero,(complete_mult c).map_one,hc]
  rw [complete_apply c (pow_ne_zero _ hp.ne_zero),Nat.primeFactors_pow p hj,
    hp.primeFactors,prod_singleton,hp.factorization_pow,Finsupp.single_eq_same]

theorem complete_growth {c : ℕ → ℕ → ℂ} {B : ℝ} (hB : 0 < B)
    (hc : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖c p j‖ ≤ exp B * ((p:ℝ)^2)^j) :
    ∃ d : ℝ, ∀ n : ℕ, n ≠ 0 → ‖complete c n‖ ≤ (n:ℝ)^d := by
  let d := B / log 2
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have hd : 0 ≤ d := div_nonneg hB.le hl.le
  refine ⟨d+2,fun n hn => ?_⟩
  rw [complete_apply c hn,norm_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((↑(p^(n.factorization p)):ℝ))^(d+2) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      let j := n.factorization p
      have hj : j ≠ 0 := Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact hp)
      have ht : 2 ≤ (↑(p^j):ℝ) := by exact_mod_cast hp'.two_le.trans (Nat.le_self_pow hj p)
      have he : exp B ≤ (↑(p^j):ℝ)^d := by
        apply le_trans _ (rpow_le_rpow (by norm_num) ht hd)
        rw [rpow_def_of_pos (by norm_num),show log 2 * d = B from mul_div_cancel₀ B hl.ne']
      have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ ((p:ℝ)^2)^j by positivity)
      change ‖c p j‖ ≤ (↑(p^j):ℝ)^(d+2)
      rw [rpow_add (by linarith : 0 < (↑(p^j):ℝ)),rpow_two,Nat.cast_pow,pow_right_comm]
      simpa only [Nat.cast_pow] using (hc p hp' j).trans hh
    _ = _ := by
      rw [finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg _) _, ← Nat.cast_prod,
        ← Nat.prod_primeFactors_pow_factorization hn]

end Selberg
