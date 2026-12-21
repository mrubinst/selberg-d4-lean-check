module

public import SelbergOrthogonality.Rounding
public import SelbergOrthogonality.Large

@[expose] public section

/-! # Opposite coefficients of full size at infinitely many primes -/

noncomputable section
open Real Finset Filter
namespace Selberg

theorem weight_infinite {S : Set ℕ} {B : ℝ}
    (h : ∀ᶠ x : ℝ in atTop, |weight S x - W x| ≤ B) : S.Infinite := by
  classical
  intro hf
  let f (p : ℕ) := log p ^ 40 / p
  let M := ∑ p ∈ hf.toFinset, f p
  have hw (x : ℝ) : weight S x ≤ M := by
    unfold weight M
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun p hp => hf.mem_toFinset.mpr (mem_filter.mp hp).2)
      (fun _ _ _ => by positivity)
  obtain ⟨x,h₁,h₂,h₃⟩ := (h.and ((tendsto_log_atTop.eventually_ge_atTop 1).and
    ((tendsto_log_atTop.const_mul_atTop leading_pos).eventually_gt_atTop (M+B)))).exists
  have hl := (abs_le.mp h₁).1
  change -B ≤ weight S x - (leading * log x + secondary * log (log x)) at hl
  change M+B < leading * log x at h₃
  linarith [hw x,mul_nonneg secondary_pos.le (log_nonneg h₂)]

theorem Profile.pair_W {S : Set ℕ} {a b : Coeff} {e f B : ℝ}
    (ha : Profile S a e) (hb : Profile S b f)
    (hw : ∀ᶠ x : ℝ in atTop, |weight S x - W x| ≤ B) : PairAsymptotic a b (e*f) W := by
  refine ⟨(∑' p : ℕ, ordinary p ^ 2 / p) + |e*f| * B,?_⟩
  filter_upwards [hw] with x hx
  apply (norm_sub_le_norm_sub_add_norm_sub _ (↑(e*f * weight S x) : ℂ) _).trans
  apply add_le_add (ha.corr_bound hb x)
  rw [← Complex.ofReal_sub, ← mul_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

/-- Both signs on the same infinite set of primes. The remaining prime
coefficients are bounded by (log p)^(-3). -/
def ExactProfile (a b : Coeff) : Prop :=
  ∃ S : Set ℕ, S.Infinite ∧ (∀ p ∈ S, Nat.Prime p) ∧
    Profile S a 1 ∧ Profile S b (-1) ∧
    ∃ B : ℝ, ∀ᶠ x : ℝ in atTop, |weight S x - W x| ≤ B

theorem PrimeError.exact_examples (h : PrimeError) :
    ∃ a b, LargeExamples a b ∧ ExactProfile a b := by
  classical
  obtain ⟨Y,q,hq,hY⟩ := (h.construct .large).exists
  obtain ⟨S,hS,B,hB⟩ := h.full_weight Y
  have hx (e : ℝ) (he : |e| = 1) : ∃ a, Constructed .large hq a ∧ Profile S a e := by
    let v := fun p : ℕ => if p ∈ S then e * log p ^ 20 else 0
    have hv : Prescription .large v := by
      intro p hp
      have h₀ : 0 ≤ log p ^ 20 := by positivity
      simp only [Mode.cap,hp,Mode.σ,↓reduceIte,neg_zero,rpow_zero,mul_one,v]
      split
      · rw [abs_mul,he,one_mul,abs_of_nonneg h₀]
      · rwa [abs_zero]
    obtain ⟨w,hw,hc⟩ := hY v hv
    refine ⟨_,hc,fun p hp => ?_⟩
    unfold coefficients
    rw [extend_prime _ hp]
    constructor
    · intro hs
      obtain ⟨hc,hy⟩ := hS p hs
      rw [localValue,ite_eq_left hy,ite_eq_left hc,show v p = _ from ite_eq_left hs]
    · intro hs
      rw [Complex.norm_real,Real.norm_eq_abs]
      by_cases hc : chosen p
      · have hz : localValue Y v w p = 0 := by simp [localValue,v,hc,hs]
        rw [hz,abs_zero]
        exact ordinary_nonneg _
      simpa only [Mode.cap,ite_eq_right hc] using hv.cap' hw hp
  obtain ⟨a,ha,ha'⟩ := hx 1 (by simp)
  obtain ⟨b,hb,hb'⟩ := hx (-1) (by simp)
  refine ⟨a,b,⟨⟨q,hq,by norm_num [Mode.k],ha,hb,ha.product_one,hb.product_one⟩,?_,?_,?_,?_⟩,
    S,weight_infinite hB,fun p hp => chosen_prime (hS p hp).1,ha',hb',B,hB⟩
  · simpa using ha'.pair_W ha' hB
  · simpa using hb'.pair_W hb' hB
  · simpa using ha'.pair_W hb' hB
  · simpa using hb'.pair_W ha' hB

end Selberg
