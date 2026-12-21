module

public import SelbergOrthogonality.LogTaylor
public import Mathlib.NumberTheory.LSeries.Injectivity

@[expose] public section

/-! # The logarithmic Euler series on Re s > 1 -/

noncomputable section
open Real Filter
open scoped Topology
namespace Selberg

theorem prime_power_norm {p : ℕ} (hp : p.Prime) (s : ℂ) :
    ‖(p:ℂ)^(-s)‖ = (p:ℝ)^(-s.re) := by
  rw [← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hp.pos),Complex.neg_re]

theorem prime_power_lt {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    ‖(p:ℂ)^(-s)‖ < (p:ℝ)⁻¹ := by
  rw [prime_power_norm hp,← rpow_neg_one]
  exact rpow_lt_rpow_of_exponent_lt (Nat.one_lt_cast.mpr hp.one_lt) (neg_lt_neg hs)

theorem logTerm_summable {a : Coeff} (ha : Ramanujan a) {θ C : ℝ} {b : ℕ → ℕ → ℂ}
    (ht : θ < 1/2) (hC : 0 < C)
    (hb : ∀ p : ℕ, p.Prime → b p 1 = a p ∧
      ∀ j : ℕ, 0 < j → ‖b p j‖ ≤ C * (p:ℝ)^((j:ℝ)*θ))
    {s : ℂ} (hs : 1 < s.re) : Summable (logTerm b s) := by
  let q := (2:ℝ)^(θ-s.re)
  have hq : 0 < q := rpow_pos_of_pos (by norm_num) _
  have ht' : θ-s.re < 0 := by linarith
  have hq' : q < 1 := by
    simpa using rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) ht'
  let first (p : Nat.Primes) := ‖a p.val‖ / (p.val:ℝ)^s.re
  let rem (p : Nat.Primes) := C * (p.val:ℝ)^((θ-s.re)*2)
  have h₁ : Summable first := (ha.absSum hs).comp_injective Subtype.val_injective
  have h₂ : Summable rem := ((summable_nat_rpow.mpr (by linarith :
    (θ-s.re)*2 < -1)).comp_injective (Subtype.val_injective (p := Nat.Prime))).mul_left C
  have ht₁ : Summable (fun j : ℕ => if j = 0 then (1:ℝ) else 0) :=
    (hasSum_single 0 (by intro j hj; simp [hj])).summable
  have ht₂ : Summable (fun j : ℕ => q^(j-1)) := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_geometric_of_lt_one hq.le hq'
  have H₁ := h₁.mul_of_nonneg ht₁ (fun _ => by unfold first; positivity)
    (fun _ => by split <;> simp)
  have H₂ := h₂.mul_of_nonneg ht₂ (fun _ => by unfold rem; positivity)
    (fun _ => by positivity)
  apply (H₁.add H₂).of_norm_bounded
  rintro ⟨p,j⟩
  have hp : Nat.Prime p.val := p.property
  have hp₀ : 0 < (p.val:ℝ) := Nat.cast_pos.mpr hp.pos
  cases j with
  | zero =>
    simp only [logTerm,Nat.zero_add,pow_one,↓reduceIte,mul_one,first,
      (hb _ hp).1,norm_mul,prime_power_norm hp,rpow_neg hp₀.le,← div_eq_mul_inv]
    exact le_add_of_nonneg_right (by unfold rem; positivity)
  | succ j =>
    have h : LogBound p.val θ C (b p.val) := ⟨hp,ht,hC,(hb _ hp).2⟩
    apply (h.term_le (j+1) ((p.val:ℂ)^(-s))).trans
    have hx : (p.val:ℝ)^(θ-s.re) ≤ q :=
      rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp.two_le) ht'.le
    simp only [Nat.succ_ne_zero,↓reduceIte,mul_zero,zero_add,Nat.add_sub_cancel,
      prime_power_norm hp,← rpow_add hp₀,← sub_eq_add_neg,rem,
      rpow_mul hp₀.le (θ-s.re) 2,rpow_two]
    rw [show j+1+1 = 2+j by omega,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx j) (by positivity)

theorem exp_log_product {b : ℕ → ℕ → ℂ} {s : ℂ} (h : Summable (logTerm b s)) :
    HasProd (fun p : Nat.Primes => logFactor (b p.val) ((p.val:ℂ)^(-s)))
      (Complex.exp (∑' i, logTerm b s i)) := by
  rw [h.tsum_prod]
  exact h.prod.hasSum.cexp

theorem Member.globalEuler {a : Coeff} (ha : Member a) : GlobalEuler a := by
  classical
  obtain ⟨θ,C,hθ,hC,hp⟩ := ha.euler
  choose! b hb using hp
  refine ⟨θ,C,b,hθ,hC,fun p h => (hb p h).2.1,fun s hs => ?_⟩
  have hf := logTerm_summable (a := a) (b := b) ha.ramanujan hθ hC
    (fun p h => ⟨(hb p h).1,(hb p h).2.1⟩) hs
  have hu : Summable (LSeries.term a s) := ha.ramanujan.summable hs
  have hh := hasProd_of_LSeries ha.mult (s := s) hu.hasSum
  refine ⟨hf,hh.unique ((exp_log_product hf).congr_fun ?_)⟩
  intro p
  rw [← localSeries_eval]
  obtain ⟨l,h₁,h₂⟩ := (hb _ p.property).2.2 _ (prime_power_lt p.property hs)
  rw [localSeries,logFactor,localLog,h₁.tsum_eq,h₂.tsum_eq]

theorem localLog_sum {p : ℕ} {b : ℕ → ℂ} {θ C : ℝ} (h : LogBound p θ C b)
    {z : ℂ} (hz : ‖z‖ < (p:ℝ)⁻¹) :
    HasSum (fun j : ℕ => b (j+1)*z^(j+1)) (localLog b z) := by
  have hp : 1 < (p:ℝ) := Nat.one_lt_cast.mpr h.prime.one_lt
  have hp₀ := zero_lt_one.trans hp
  let q := (p:ℝ)^θ * ‖z‖
  have hq : q < 1 := by
    unfold q
    apply (mul_lt_mul_of_pos_left hz (rpow_pos_of_pos hp₀ _)).trans
    rw [← rpow_neg_one,← rpow_add hp₀]
    simpa using (rpow_lt_rpow_of_exponent_lt hp (by linarith [h.exponent] : θ + -1 < 0))
  have hq' : 0 ≤ q := by unfold q; positivity
  apply Summable.hasSum
  have ht : Summable (fun j : ℕ => C * q^(j+1)) := by
    simp only [pow_succ]
    exact ((summable_geometric_of_lt_one hq' hq).mul_right _).mul_left _
  exact ht.of_norm_bounded fun j => h.term_le j z

theorem GlobalEuler.local_axioms {a : Coeff} (hg : GlobalEuler a) (hr : Ramanujan a) :
    a.IsMultiplicative ∧ Euler a := by
  obtain ⟨θ,C,b,hθ,hC,hb,he⟩ := hg
  have ht (p : ℕ) (hp : p.Prime) : LogBound p θ C (b p) := ⟨hp,hθ,hC,hb p hp⟩
  let c := fun p => logCoeff (b p)
  let f := complete c
  obtain ⟨d,hd⟩ := complete_growth (c := c) (by positivity : 0 < 2*C)
    (fun p hp => (ht p hp).coefficient)
  have hsum (s : ℂ) (hs : d+1 < s.re) : LSeriesSummable f s := by
    apply LSeriesSummable_of_le_const_mul_rpow hs
    exact ⟨1,fun n hn => by rw [add_sub_cancel_right,one_mul]; exact hd n hn⟩
  have hep (s : ℂ) (hs : 1 < s.re) (hs' : d+1 < s.re) : LSeries f s = LSeries a s := by
    obtain ⟨h₁,h₂⟩ := he s hs
    rw [h₂]
    have hh : Summable (LSeries.term f s) := hsum s hs'
    apply (hasProd_of_LSeries (complete_mult c) (s := s) hh.hasSum).unique
    apply (exp_log_product h₁).congr_fun
    intro p
    rw [← localSeries_eval,localSeries]
    have hz := (ht _ p.property).series (prime_power_lt p.property hs)
    simp_rw [complete_pp p.property (show c p.val 0 = 1 from logCoeff_zero _)]
    exact hz.tsum_eq
  have h₁ : LSeries.abscissaOfAbsConv f < ⊤ :=
    (hsum ((d+2:ℝ):ℂ) (by simp)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have h₂ : LSeries.abscissaOfAbsConv a < ⊤ :=
    (hr.summable (s := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  have heq : f = a := by
    apply ArithmeticFunction.ext
    intro n
    by_cases hn : n = 0
    · simp [hn]
    apply LSeries.eq_of_LSeries_eventually_eq h₁ h₂ _ hn
    filter_upwards [eventually_gt_atTop 1,eventually_gt_atTop (d+1)] with x hx hd
    exact hep x hx hd
  rw [← heq]
  refine ⟨complete_mult _,θ,C,hθ,hC,fun p hp => ⟨b p,?_,hb p hp,?_⟩⟩
  · rw [← (ht p hp).first]
    exact (by simpa using (complete_pp hp (show c p 0 = 1 from logCoeff_zero _) 1).symm)
  · intro z hz
    refine ⟨_,localLog_sum (ht p hp) hz,?_⟩
    unfold f
    simp_rw [complete_pp hp (show c p 0 = 1 from logCoeff_zero _)]
    exact (ht p hp).series hz

theorem member_iff_selbergClass (a : Coeff) : Member a ↔ SelbergClass a := by
  constructor
  · intro h
    exact ⟨h.mult.map_one,h.ramanujan,h.globalEuler,h.analytic⟩
  · rintro ⟨_,hr,he,hc⟩
    obtain ⟨hm,hl⟩ := he.local_axioms hr
    exact ⟨hm,hr,hl,hc⟩

theorem primitive_iff_selbergClass (a : Coeff) :
    Primitive a ↔ SelbergClass a ∧ a ≠ 1 ∧ ∀ b c, SelbergClass b → SelbergClass c →
      a = b*c → b = 1 ∨ c = 1 := by
  simp only [Primitive,member_iff_selbergClass]

/-- The logarithm picked out by the Euler series tends uniformly to zero on the right. -/
theorem logTerm_tendsto_zero {b : ℕ → ℕ → ℂ} (h : Summable (logTerm b 2)) :
    Tendsto (fun s : ℂ => ∑' i, logTerm b s i) (comap Complex.re atTop) (𝓝 0) := by
  have ht : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  have hi (i : Nat.Primes × ℕ) : Tendsto (fun s => logTerm b s i)
      (comap Complex.re atTop) (𝓝 0) := by
    obtain ⟨p,j⟩ := i
    have hp : 1 < (p.val:ℝ) := Nat.one_lt_cast.mpr p.property.one_lt
    have hz : Tendsto (fun s : ℂ => (p.val:ℂ)^(-s)) (comap Complex.re atTop) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [prime_power_norm p.property,rpow_neg (Nat.cast_nonneg _)]
      exact tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop_of_base_gt_one _ hp).comp ht)
    simpa [logTerm] using (hz.pow (j+1)).const_mul (b p.val (j+1))
  have hb : ∀ᶠ s : ℂ in comap Complex.re atTop, ∀ i, ‖logTerm b s i‖ ≤ ‖logTerm b 2 i‖ := by
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with s hs i
    simp only [logTerm,norm_mul,norm_pow,prime_power_norm i.1.property,Complex.re_ofNat]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr i.1.property.one_le)
        (neg_le_neg hs)) _) (norm_nonneg _)
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℂ)) h.norm hi hb

end Selberg
