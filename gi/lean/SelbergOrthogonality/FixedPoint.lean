module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Contraction in a pointwise weighted ball

The weight is allowed to vanish. Limits and measurability are taken
pointwise, so the conclusion is an equation at every coordinate.
-/

noncomputable section
open Filter
namespace Selberg

variable {X : Type*} [MeasurableSpace X]

def Within (w f : X → ℝ) : Prop := Measurable f ∧ ∀ x, |f x| ≤ w x

def Close (w f g : X → ℝ) (r : ℝ) : Prop := ∀ x, |f x - g x| ≤ r * w x

theorem weighted_fixed {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (F : (X → ℝ) → X → ℝ)
    (hF : ∀ f, Within w f → Within w (F f))
    (hc : ∀ f g, Within w f → Within w g → ∀ r : ℝ, 0 ≤ r → Close w f g r →
      Close w (F f) (F g) (r/2)) :
    ∃ f, Within w f ∧ F f = f := by
  let u (n : ℕ) := F^[n] (0 : X → ℝ)
  have hsucc (n : ℕ) : u (n+1) = F (u n) := Function.iterate_succ_apply' _ _ _
  have hu (n : ℕ) : Within w (u n) := by
    induction n with
    | zero => exact ⟨measurable_const, fun x => by simpa [u] using hw x⟩
    | succ n ih => rw [hsucc]; exact hF _ ih
  let r (N : ℕ) := 2 * ((1:ℝ)/2)^N
  have hr (N : ℕ) : 0 ≤ r N := by unfold r; positivity
  have hbound (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) : Close w (u n) (u m) (r N) := by
    induction N generalizing n m with
    | zero =>
      intro x
      apply (abs_sub _ _).trans
      rw [show r 0 = 2 by simp [r],two_mul]
      exact add_le_add ((hu n).2 _) ((hu m).2 _)
    | succ N ih =>
      cases n with
      | zero => omega
      | succ n =>
        cases m with
        | zero => omega
        | succ m =>
          rw [hsucc n,hsucc m,show r (N+1) = r N / 2 by unfold r; rw [pow_succ]; ring]
          exact hc _ _ (hu _) (hu _) _ (hr _) (ih _ _ (by omega) (by omega))
  have hlim (x : X) : Tendsto (fun n => r n * w x) atTop (nhds 0) := by
    have he := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa [r] using (he.const_mul 2).mul_const (w x)
  have hseq (x : X) : CauchySeq fun n => u n x := by
    apply cauchySeq_of_le_tendsto_0 _ _ (hlim x)
    intro n m N hn hm
    exact (Real.dist_eq _ _).trans_le (hbound N n m hn hm x)
  choose f hf using (fun x => cauchySeq_tendsto_of_complete (hseq x))
  have hmem : Within w f := by
    refine ⟨measurable_of_tendsto_metrizable (f := u) (fun n => (hu n).1)
      (tendsto_pi_nhds.mpr hf),fun x => ?_⟩
    exact le_of_tendsto (hf x).abs (Eventually.of_forall fun n => (hu n).2 x)
  have happ (n : ℕ) : Close w (u n) f (r n) := by
    intro x
    exact le_of_tendsto ((hf x).const_sub (u n x)).abs
      ((eventually_ge_atTop n).mono fun m hm => hbound n n m le_rfl hm x)
  refine ⟨f,hmem,?_⟩
  funext x
  have ht : Tendsto (fun n => u (n+1) x) atTop (nhds (F f x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim x)
      (fun _ => dist_nonneg)
    intro n
    dsimp only
    rw [Real.dist_eq,hsucc]
    exact (hc _ _ (hu n) hmem _ (hr n) (happ n) x).trans
      (mul_le_mul_of_nonneg_right (half_le_self (hr _)) (hw x))
  exact tendsto_nhds_unique ht ((hf x).comp (tendsto_add_atTop_nat 1))

end Selberg
