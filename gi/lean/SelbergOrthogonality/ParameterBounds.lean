module

public import SelbergOrthogonality.GlobalLog

@[expose] public section

/-! # Common bounds on the data of a finite family of Selberg functions -/

noncomputable section
open Real Filter
open scoped Topology ComplexConjugate
namespace Selberg.Selection

def height (B : ℕ) (R : ℝ) := exp (((B:ℝ)*(1+R))^B)

def exponent (B : ℕ) : ℝ := 1/2 - (B:ℝ)⁻¹

structure ArchBounds (B : ℕ) (A : Archimedean) : Prop where
  rank : A.r ≤ B
  scale : (B:ℝ)⁻¹ ≤ A.Q ∧ A.Q ≤ B
  weights : ∀ j, (B:ℝ)⁻¹ ≤ A.weight j ∧ A.weight j ≤ B
  shifts : ∀ j, ‖A.shift j‖ ≤ B

def LocalBounds (B : ℕ) (a : Coeff) (p : ℕ) : Prop :=
  ∃ b : ℕ → ℂ, b 1 = a p ∧
    (∀ j : ℕ, 0 < j → ‖b j‖ ≤ B * (p:ℝ)^((j:ℝ) * exponent B)) ∧
    ∀ z : ℂ, ‖z‖ < (p:ℝ)⁻¹ →
      ∃ l : ℂ, HasSum (fun j : ℕ => b (j+1) * z^(j+1)) l ∧
        HasSum (fun j : ℕ => a (p^j) * z^j) (Complex.exp l)

def AnalyticBounds (B : ℕ) (a : Coeff) : Prop :=
  ∃ (A : Archimedean) (g : ℂ → ℂ), ArchBounds B A ∧
    Continuation a A B g ∧ ∀ z, ‖g z‖ ≤ height B ‖z‖

def Nonconstant (B : ℕ) (a : Coeff) : Prop :=
  ∃ n : Fin (B+1), 2 ≤ n.val ∧ (B:ℝ)⁻¹ ≤ ‖a n.val‖

structure Controlled (B : ℕ) (a : Coeff) : Prop where
  member : Member a
  analytic : AnalyticBounds B a
  euler : ∀ p, Nat.Prime p → LocalBounds B a p
  nonconstant : Nonconstant B a

theorem height_order {B : ℕ} (hB : 0 < B) {g : ℂ → ℂ}
    (hg : ∀ z, ‖g z‖ ≤ height B ‖z‖) : FiniteOrder g :=
  ⟨(B:ℝ)^B,by positivity,B,fun z => by simpa only [height,mul_pow] using hg z⟩

theorem inv_eventually {x : ℝ} (hx : 0 < x) :
    ∀ᶠ B : ℕ in atTop, (B:ℝ)⁻¹ ≤ x :=
  ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually_lt_const hx).mono
    fun _ h => h.le

theorem cast_eventually (x : ℝ) : ∀ᶠ B : ℕ in atTop, x ≤ (B:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x)

theorem arch_eventually (A : Archimedean) : ∀ᶠ B in atTop, ArchBounds B A := by
  have hw (i : Fin A.r) := (inv_eventually (A.hw i)).and (cast_eventually (A.weight i))
  filter_upwards [eventually_ge_atTop A.r,inv_eventually A.hQ,cast_eventually A.Q,
    eventually_all.mpr hw,eventually_all.mpr (fun i => cast_eventually ‖A.shift i‖)]
    with B hr hq hq' hl hs
  exact ⟨hr,⟨hq,hq'⟩,hl,hs⟩

theorem height_eventually {g : ℂ → ℂ} (hg : FiniteOrder g) (m : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ z : ℂ, ‖(z-1)^(B-m) * g z‖ ≤ height B ‖z‖ := by
  obtain ⟨C,hC,d,hd⟩ := hg
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop 2,cast_eventually C]
    with B hBd hB hBC z
  have hb : 2 ≤ (B:ℝ) := by exact_mod_cast hB
  have hR : 1 ≤ 1+‖z‖ := by simp
  have hle : ‖z-1‖ ≤ exp (1+‖z‖) := by
    have h := norm_sub_le z 1
    rw [norm_one] at h
    linarith [add_one_le_exp (1+‖z‖)]
  rw [norm_mul,norm_pow]
  calc
    _ ≤ exp (1+‖z‖) ^ B * exp (C*(1+‖z‖)^d) := by
      apply mul_le_mul _ (hd z) (norm_nonneg _) (by positivity)
      exact (pow_le_pow_left₀ (norm_nonneg _) hle _).trans
        (pow_le_pow_right₀ (one_le_exp (by positivity)) (Nat.sub_le _ _))
    _ ≤ height B ‖z‖ := by
      rw [← exp_nat_mul,← exp_add,height,exp_le_exp,mul_pow]
      have hs : (B:ℝ) + C ≤ (B:ℝ)^B := by
        have hp := pow_le_pow_right₀ (by linarith : 1 ≤ (B:ℝ)) hB
        nlinarith
      apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity))
      rw [add_mul]
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa using pow_le_pow_right₀ hR (show 1 ≤ B by omega)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hBd) hC.le

theorem analytic_eventually {a : Coeff} (ha : Member a) :
    ∀ᶠ B in atTop, AnalyticBounds B a := by
  obtain ⟨A,m,g,h⟩ := ha.analytic
  filter_upwards [arch_eventually A,height_eventually h.order m,eventually_ge_atTop m,
    eventually_gt_atTop 0] with B hA hB hm h0
  let G := fun z : ℂ => (z-1)^(B-m) * g z
  have he (z : ℂ) (hz : z ≠ 1) : G z / (z-1)^B = g z / (z-1)^m := by
    unfold G
    rw [pow_sub₀ _ (sub_ne_zero.mpr hz) hm]
    field_simp
  refine ⟨A,G,hA,⟨(by unfold G; have := h.entire; fun_prop),height_order h0 hB,?_,?_⟩,hB⟩
  · intro s hs
    rw [he s (by intro he; simp [he] at hs)]
    exact h.series s hs
  · intro s hs hs'
    rw [he s (by intro he; simp [he] at hs'),he _ (by
      intro he; have := congrArg Complex.re he; simp at this; linarith)]
    exact h.equation s hs hs'

theorem euler_eventually {a : Coeff} (ha : Member a) :
    ∀ᶠ B in atTop, ∀ p, Nat.Prime p → LocalBounds B a p := by
  obtain ⟨θ,C,hθ,hC,h⟩ := ha.euler
  filter_upwards [inv_eventually (sub_pos.mpr hθ),cast_eventually C] with B ht hc p hp
  obtain ⟨b,hb,hb',hs⟩ := h p hp
  refine ⟨b,hb,fun j hj => (hb' _ hj).trans ?_,hs⟩
  exact mul_le_mul hc (rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp.one_le)
    (mul_le_mul_of_nonneg_left (by unfold exponent; linarith) (by positivity)))
    (by positivity) (by positivity)

theorem nonconstant_eventually {a : Coeff} (ha : Member a) (hn : a ≠ 1) :
    ∀ᶠ B in atTop, Nonconstant B a := by
  have hex : ∃ n : ℕ, 2 ≤ n ∧ a n ≠ 0 := by
    by_contra! h
    apply hn
    apply ArithmeticFunction.ext
    intro n
    match n with
    | 0 => simp
    | 1 => simp [ha.mult.map_one]
    | n+2 => rw [h _ (by omega),ArithmeticFunction.one_apply_ne (by omega : n+2 ≠ 1)]
  obtain ⟨n,h2,h⟩ := hex
  filter_upwards [eventually_ge_atTop n,inv_eventually (norm_pos_iff.mpr h)] with B hB hh
  exact ⟨⟨n,by omega⟩,h2,hh⟩

theorem controlled_eventually {a : Coeff} (ha : Member a) (hn : a ≠ 1) :
    ∀ᶠ B in atTop, Controlled B a := by
  filter_upwards [analytic_eventually ha,euler_eventually ha,nonconstant_eventually ha hn]
    with B h₁ h₂ h₃
  exact ⟨ha,h₁,h₂,h₃⟩

theorem Controlled.ne_one {B : ℕ} (hB : 0 < B) {a : Coeff} (ha : Controlled B a) : a ≠ 1 := by
  intro h
  obtain ⟨i,hi,hi'⟩ := ha.nonconstant
  rw [h,ArithmeticFunction.one_apply_ne (by omega : i.val ≠ 1),norm_zero] at hi'
  exact hi'.not_gt (by positivity)

end Selberg.Selection
