module

public import SelbergOrthogonality.Projected
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! # Discrete and continuous parts of the correction -/

noncomputable section
open Real Filter MeasureTheory Set
namespace Selberg

abbrev Space := ℕ ⊕ ℝ

def pt : Space → ℝ := Sum.elim Nat.cast id

theorem pt_measurable : Measurable pt :=
  (measurable_of_countable _).sumElim measurable_id

@[simp] theorem pt_nat (n : ℕ) : pt (.inl n) = n := rfl
@[simp] theorem pt_real (x : ℝ) : pt (.inr x) = x := rfl

def mixed : Measure Space :=
  (Measure.count : Measure ℕ).map Sum.inl + (volume.restrict (Ioi (0:ℝ))).map Sum.inr

instance : SFinite mixed := by unfold mixed; infer_instance

theorem split_measurable {f : Space → ℝ} (h : Measurable (fun x : ℝ => f (.inr x))) :
    Measurable f := by
  have he : f = Sum.elim (fun n : ℕ => f (.inl n)) (fun x : ℝ => f (.inr x)) := by
    ext z; cases z <;> rfl
  exact he.symm ▸ (measurable_of_countable _).sumElim h

theorem mixed_integrable {f : Space → ℝ} (hm : Measurable f)
    (hs : Summable fun n : ℕ => f (.inl n))
    (hi : IntegrableOn (fun x : ℝ => f (.inr x)) (Ioi 0)) : Integrable f mixed := by
  rw [mixed,integrable_add_measure,integrable_map_measure hm.aestronglyMeasurable
    measurable_inl.aemeasurable,integrable_map_measure hm.aestronglyMeasurable
    measurable_inr.aemeasurable]
  exact ⟨integrable_count_iff.mpr hs.norm,hi⟩

theorem mixed_integral {f : Space → ℝ} (hf : Integrable f mixed) :
    ∫ z, f z ∂mixed = (∑' n : ℕ, f (.inl n)) + ∫ x : ℝ in Ioi 0, f (.inr x) := by
  obtain ⟨ha,hb⟩ := integrable_add_measure.mp hf
  have hc := (integrable_map_measure ha.aestronglyMeasurable measurable_inl.aemeasurable).mp ha
  rw [mixed, integral_add_measure ha hb, integral_map measurable_inl.aemeasurable
    ha.aestronglyMeasurable, integral_map measurable_inr.aemeasurable hb.aestronglyMeasurable]
  congr 1
  change ∫ n, (f ∘ Sum.inl) n ∂(Measure.count : Measure ℕ) = _
  rw [integral_countable hc]
  simp [Measure.real]

theorem mixed_sum {f : Space → ℝ} (hf : Integrable f mixed) :
    Summable fun n : ℕ => f (.inl n) := by
  have ha := (integrable_add_measure.mp hf).1
  have hc := (integrable_map_measure ha.aestronglyMeasurable measurable_inl.aemeasurable).mp ha
  exact (integrable_count_iff.mp hc).of_norm

namespace Mode

/-- Envelope of the input to the integral operator, including the unit term. -/
def seedBound (d : Mode) (Y : ℝ) : Space → ℝ :=
  Sum.elim (fun n => d.u Y n * (n:ℝ) ^ (-d.σ))
    (fun x : ℝ => if 0 < x then x ^ (-d.β) else 0)

/-- Envelope of the correction, zero away from the free primes on the discrete side. -/
def allowance (d : Mode) (Y : ℝ) : Space → ℝ :=
  Sum.elim (fun p : ℕ => if Y ≤ (p:ℝ) ∧ p.Prime ∧ ¬ chosen p then
    ordinary p * (p:ℝ) ^ (-d.σ) else 0)
    (fun x : ℝ => if 0 < x then x ^ (-d.β) else 0)

variable (d : Mode) (Y : ℝ)

theorem seedBound_nonneg (z : Space) : 0 ≤ d.seedBound Y z := by
  cases z with
  | inl n => exact mul_nonneg (d.u_nonneg _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
  | inr x => simp only [seedBound, Sum.elim_inr]; split <;> positivity

theorem allowance_nonneg (z : Space) : 0 ≤ d.allowance Y z := by
  cases z with
  | inl p =>
    simp only [allowance,Sum.elim_inl]
    split
    · exact mul_nonneg (ordinary_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  | inr x => simp only [allowance,Sum.elim_inr]; split <;> positivity

theorem seedBound_measurable : Measurable (d.seedBound Y) := by
  apply split_measurable
  simp only [seedBound,Sum.elim_inr]
  exact Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const

theorem allowance_measurable : Measurable (d.allowance Y) := by
  apply split_measurable
  exact (d.seedBound_measurable Y).comp measurable_inr

theorem seedBound_zero : d.seedBound Y (.inl 0) = 0 := by
  simp [seedBound,u,B]

theorem allowance_zero : d.allowance Y (.inl 0) = 0 := by
  simp [allowance,Nat.not_prime_zero]

end Mode

namespace Sampler
variable {d : Mode} {Y : ℝ} (A : Sampler d Y)

/-- On the discrete side the output gives the prime correction. On the
continuous side it cancels the density in the input. -/
def L (q x : ℝ) (v : Space) :=
  if 0 < Sum.elim (fun _ : ℕ => (0:ℝ)) id v then
    A.K q x (pt v) else -A.D x (Sum.elim id (fun _ => (0:ℕ)) v)

@[simp] theorem L_nat (q x : ℝ) (p : ℕ) : A.L q x (.inl p) = -A.D x p := by
  simp [L]

theorem L_real (q x : ℝ) {y : ℝ} (hy : 0 < y) : A.L q x (.inr y) = A.K q x y := by
  simp [L,hy]

theorem L_zero (q x : ℝ) {y : ℝ} (hy : y ≤ 0) : A.L q x (.inr y) = 0 := by
  have h : A.D x 0 = 0 := by
    by_contra h
    exact Nat.not_prime_zero (A.supported h).2.1
  simp [L,hy.not_gt,h]

theorem L_measurable (q : ℝ) : Measurable (fun t : Space × Space =>
    A.L q (pt t.1) t.2) := by
  have hm : Measurable (Sum.elim (fun _ : ℕ => (0:ℝ)) id) :=
    measurable_const.sumElim measurable_id
  have hn : Measurable (Sum.elim id (fun _ : ℝ => (0:ℕ))) :=
    measurable_id.sumElim measurable_const
  have hD : Measurable (fun t : ℝ × ℕ => A.D t.1 t.2) :=
    measurable_from_prod_countable_left A.meas
  have hx : Measurable (fun t : Space × Space => pt t.1) := pt_measurable.comp measurable_fst
  have hy : Measurable (fun t : Space × Space => pt t.2) := pt_measurable.comp measurable_snd
  have hi : Measurable (fun t : Space × Space => Sum.elim id (fun _ : ℝ => (0:ℕ)) t.2) :=
    hn.comp measurable_snd
  have h₁ := (A.K_measurable q).comp (hx.prodMk hy)
  have h₂ := (hD.comp (hx.prodMk hi)).neg
  unfold L
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (hm.comp measurable_snd)
  · exact h₁
  · exact h₂

end Sampler
end Selberg
