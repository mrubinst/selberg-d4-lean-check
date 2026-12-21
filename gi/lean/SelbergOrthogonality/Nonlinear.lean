module

public import SelbergOrthogonality.FixedPoint
public import SelbergOrthogonality.MixedMeasure

@[expose] public section

/-! # The nonlinear map from prime corrections to the seed -/

noncomputable section
open Real Filter Finset
namespace Selberg

theorem product_half {v v' b : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (s : Finset ℕ) (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ i ∈ s, |v i| ≤ b i / 2 ∧ |v' i| ≤ b i / 2 ∧
      |v i - v' i| ≤ r * (b i / 2)) :
    |∏ i ∈ s, v i| ≤ ∏ i ∈ s, b i ∧
    |(∏ i ∈ s, v i) - ∏ i ∈ s, v' i| ≤ r * ∏ i ∈ s, b i := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    have hb' (j : ℕ) (hj : j ∈ s) := hb j (mem_insert_of_mem hj)
    have h₁ := hb i (mem_insert_self ..)
    have h₂ := prod_nonneg hb'
    obtain ⟨h₃,h₄⟩ := ih hb' (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨ha,hb,hc⟩ := h i (mem_insert_self ..)
    rw [prod_insert hi,prod_insert hi,prod_insert hi,abs_mul]
    refine ⟨mul_le_mul (ha.trans (half_le_self h₁)) h₃ (abs_nonneg _) h₁,?_⟩
    rw [show v i * (∏ j ∈ s, v j) - v' i * (∏ j ∈ s, v' j) =
      (v i-v' i) * (∏ j ∈ s, v j) + v' i * ((∏ j ∈ s, v j) - ∏ j ∈ s, v' j) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hc h₃ (abs_nonneg _) (by positivity))
      (mul_le_mul hb h₄ (abs_nonneg _) (by positivity))).trans (le_of_eq (by ring))

theorem extend_half {v v' b : ℕ → ℝ} {r σ : ℝ} (hr : 0 ≤ r)
    (hb : ∀ p, 0 ≤ b p) (h : ∀ p : ℕ, p.Prime →
      |v p| ≤ b p * (p:ℝ)^(-σ) / 2 ∧ |v' p| ≤ b p * (p:ℝ)^(-σ) / 2 ∧
      |v p - v' p| ≤ r * (b p * (p:ℝ)^(-σ) / 2)) (n : ℕ) :
    |extend v n| ≤ extend b n * (n:ℝ)^(-σ) ∧
    |extend v n - extend v' n| ≤ r * (extend b n * (n:ℝ)^(-σ)) := by
  by_cases hn : Squarefree n
  · have he := product_half (v := v) (v' := v') (b := fun p => b p * (p:ℝ)^(-σ))
      hr n.primeFactors (fun p _ => mul_nonneg (hb _) (by positivity))
      (fun p hp => h _ (Nat.prime_of_mem_primeFactors hp))
    rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p),
      ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hn] at he
    rwa [extend_eq _ hn,extend_eq _ hn,extend_eq _ hn]
  · simp [extend_zero _ hn]

def Prescription (d : Mode) (v : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, chosen p → |v p| ≤ d.cap p * (p:ℝ)^(-d.σ)

def localValue (Y : ℝ) (v : ℕ → ℝ) (w : Space → ℝ) (p : ℕ) : ℝ :=
  if Y ≤ (p:ℝ) then (if chosen p then v p else w (.inl p)) else 0

def seed (Y : ℝ) (v : ℕ → ℝ) (w : Space → ℝ) : Space → ℝ :=
  Sum.elim (fun n => extend (localValue Y v w) n - w (.inl n)) (fun x => -w (.inr x))

theorem seed_plus (Y : ℝ) (v : ℕ → ℝ) (w : Space → ℝ) (n : ℕ) :
    seed Y v w (.inl n) + w (.inl n) = extend (localValue Y v w) n := sub_add_cancel _ _

theorem Within.zero_at {d : Mode} {Y : ℝ} {w : Space → ℝ} (hw : Within (d.allowance Y) w)
    {n : ℕ} (h : ¬(Y ≤ (n:ℝ) ∧ n.Prime ∧ ¬ chosen n)) : w (.inl n) = 0 := by
  have h' := hw.2 (.inl n)
  rw [Mode.allowance,Sum.elim_inl,ite_eq_right h] at h'
  exact abs_nonpos_iff.mp h'

theorem Within.seed_eq {d : Mode} {Y : ℝ} {w : Space → ℝ} (hw : Within (d.allowance Y) w)
    (v : ℕ → ℝ) (n : ℕ) :
    seed Y v w (.inl n) = if n.Prime ∧ ¬ chosen n then 0 else extend (localValue Y v w) n := by
  rw [seed,Sum.elim_inl]
  split
  next h =>
    rw [extend_prime _ h.1,localValue]
    by_cases hn : Y ≤ (n:ℝ)
    · rw [ite_eq_left hn,ite_eq_right h.2,sub_self]
    · rw [ite_eq_right hn,hw.zero_at (fun h => hn h.1),sub_self]
  next h => rw [hw.zero_at (fun h' => h h'.2),sub_zero]

theorem Prescription.bound {d : Mode} {Y : ℝ} {w : Space → ℝ} {v : ℕ → ℝ}
    (hv : Prescription d v) (hw : Within (d.allowance Y) w) {p : ℕ} (hp : p.Prime) :
    |localValue Y v w p| ≤ d.b Y p * (p:ℝ)^(-d.σ) / 2 := by
  unfold localValue Mode.b
  split
  next h =>
    rw [show 2*d.cap p * (p:ℝ)^(-d.σ)/2 = d.cap p * (p:ℝ)^(-d.σ) by ring]
    split
    next h' => exact hv p h'
    next h' =>
      have h₁ := hw.2 (.inl p)
      rw [Mode.allowance,Sum.elim_inl,ite_eq_left ⟨h,hp,h'⟩] at h₁
      rwa [Mode.cap,ite_eq_right h']
  next => simp

theorem Prescription.seed_bounds {d : Mode} {Y r : ℝ} {w w' : Space → ℝ} {v : ℕ → ℝ}
    (hv : Prescription d v) (hw : Within (d.allowance Y) w) (hw' : Within (d.allowance Y) w')
    (hr : 0 ≤ r) (hc : Close (d.allowance Y) w w' r) (u : Space) :
    |seed Y v w u| ≤ d.seedBound Y u ∧ |seed Y v w u - seed Y v w' u| ≤ r*d.seedBound Y u := by
  cases u with
  | inr x =>
    change |-w (.inr x)| ≤ _ ∧ |-w (.inr x) - -w' (.inr x)| ≤ _
    rw [abs_neg,neg_sub_neg,abs_sub_comm]
    exact ⟨hw.2 _,hc _⟩
  | inl n =>
    rw [hw.seed_eq,hw'.seed_eq,Mode.seedBound,Sum.elim_inl,Mode.u]
    split
    next => simp
    next =>
      apply extend_half hr (d.b_nonneg Y)
      intro p hp
      refine ⟨hv.bound hw hp,hv.bound hw' hp,?_⟩
      unfold localValue Mode.b
      split
      next h =>
        rw [show 2*d.cap p * (p:ℝ)^(-d.σ)/2 = d.cap p * (p:ℝ)^(-d.σ) by ring]
        split
        next =>
          rw [sub_self,abs_zero]
          exact mul_nonneg hr (mul_nonneg (d.cap_nonneg _) (by positivity))
        next h' =>
          have h₁ := hc (.inl p)
          rw [Mode.allowance,Sum.elim_inl,ite_eq_left ⟨h,hp,h'⟩] at h₁
          rwa [Mode.cap,ite_eq_right h']
      next => simp

theorem Prescription.seed_within {d : Mode} {Y : ℝ} {w : Space → ℝ} {v : ℕ → ℝ}
    (hv : Prescription d v) (hw : Within (d.allowance Y) w) :
    Within (d.seedBound Y) (seed Y v w) :=
  ⟨split_measurable ((hw.1.comp measurable_inr).neg),
    fun u => (hv.seed_bounds hw hw le_rfl (fun _ => by simp) u).1⟩

end Selberg
