module

public import SelbergOrthogonality.ContinuousBound
public import SelbergOrthogonality.Nonlinear

@[expose] public section

/-! # The correction equation and integration against a test function -/

noncomputable section
open Real MeasureTheory Filter
namespace Selberg.Sampler

variable {d : Mode} {Y : ℝ} (A : Sampler d Y) {q : ℝ}

def response (q : ℝ) (z : Space → ℝ) (v : Space) :=
  ∫ u, z u * A.L q (pt u) v ∂mixed

theorem response_measurable {z : Space → ℝ} (hz : Measurable z) :
    Measurable (A.response q z) := by
  have hm : StronglyMeasurable (Function.uncurry (fun u v => z u * A.L q (pt u) v)) :=
    ((hz.comp measurable_fst).mul (A.L_measurable q)).stronglyMeasurable
  exact (hm.integral_prod_left (μ := mixed)).measurable

theorem response_integrable (hc : ∀ v, A.ColumnBound q v) {z : Space → ℝ}
    (hz : Within (d.seedBound Y) z) (v : Space) :
    Integrable (fun u => z u * A.L q (pt u) v) mixed := by
  have hl := (A.L_measurable q).comp (measurable_id.prodMk (measurable_const (a := v)))
  refine (hc v).1.mono' (hz.1.mul hl).aestronglyMeasurable (Eventually.of_forall ?_)
  intro u
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hz.2 u) (abs_nonneg _)

theorem response_norm_bound (hc : ∀ v, A.ColumnBound q v) {z : Space → ℝ}
    (hz : Within (d.seedBound Y) z) (v : Space) :
    ∫ u, ‖z u * A.L q (pt u) v‖ ∂mixed ≤ d.allowance Y v / 2 := by
  apply le_trans _ (hc v).2
  refine integral_mono (A.response_integrable hc hz v).norm (hc v).1 ?_
  intro u
  simp only [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hz.2 u) (abs_nonneg _)

theorem response_within (hc : ∀ v, A.ColumnBound q v) {z : Space → ℝ}
    (hz : Within (d.seedBound Y) z) :
    Within (d.allowance Y) (A.response q z) := by
  refine ⟨A.response_measurable hz.1, fun v => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    ((A.response_norm_bound hc hz v).trans (half_le_self (d.allowance_nonneg _ _)))

theorem response_close (hc : ∀ v, A.ColumnBound q v) {z z' : Space → ℝ} {r : ℝ}
    (hz : Within (d.seedBound Y) z) (hz' : Within (d.seedBound Y) z')
    (hr : 0 ≤ r) (he : Close (d.seedBound Y) z z' r) :
    Close (d.allowance Y) (A.response q z) (A.response q z') (r/2) := by
  intro v
  have h₁ := A.response_integrable hc hz v
  have h₂ := A.response_integrable hc hz' v
  rw [response,response,← integral_sub h₁ h₂,← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_trans (integral_mono (h₁.sub h₂).norm ((hc v).1.const_mul r) (fun u => by
    change ‖z u * A.L q (pt u) v - z' u * A.L q (pt u) v‖ ≤ r * A.column q v u
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,column,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (he u) (abs_nonneg _)))
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hc v).2 hr).trans (le_of_eq (by ring))

theorem fixed (hc : ∀ v, A.ColumnBound q v) {v : ℕ → ℝ} (hv : Prescription d v) :
    ∃ w, Within (d.allowance Y) w ∧ A.response q (seed Y v w) = w := by
  apply weighted_fixed (d.allowance_nonneg Y) (fun w => A.response q (seed Y v w))
  · exact fun w hw => A.response_within hc (hv.seed_within hw)
  · intro w w' hw hw' r hr he
    exact A.response_close hc (hv.seed_within hw) (hv.seed_within hw') hr
      (fun u => (hv.seed_bounds hw hw' hr he u).2)

/-- The column estimate justifies the single use of Fubini. -/
theorem product_integrable (hc : ∀ v, A.ColumnBound q v) {z : Space → ℝ}
    (hz : Within (d.seedBound Y) z) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun v => d.allowance Y v * g (pt v)) mixed) :
    Integrable (Function.uncurry (fun u v => z u * A.L q (pt u) v * g (pt v)))
      (mixed.prod mixed) := by
  let H (u v : Space) := z u * A.L q (pt u) v * g (pt v)
  have hm : StronglyMeasurable (Function.uncurry H) :=
    (((hz.1.comp measurable_fst).mul (A.L_measurable q)).mul
      ((hg.comp pt_measurable).comp measurable_snd)).stronglyMeasurable
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (fun v => (A.response_integrable hc hz v).mul_const (g (pt v))),?_⟩
  have h₁ : StronglyMeasurable (Function.uncurry (fun u v => ‖H u v‖)) := hm.norm
  apply (hi.norm.div_const 2).mono' (h₁.integral_prod_left (μ := mixed)).aestronglyMeasurable
  refine Eventually.of_forall fun v => ?_
  change ‖∫ u, ‖H u v‖ ∂mixed‖ ≤ ‖d.allowance Y v * g (pt v)‖ / 2
  rw [norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  unfold H
  simp_rw [norm_mul _ (g (pt v)),integral_mul_const,norm_of_nonneg (d.allowance_nonneg Y v)]
  exact (mul_le_mul_of_nonneg_right (A.response_norm_bound hc hz v)
    (norm_nonneg (g (pt v)))).trans (le_of_eq (by ring))

/-- An antisymmetric test function kills the final Dirichlet coefficients.
The continuous part of the seed cancels exactly against the response. -/
theorem test_identity (hc : ∀ v, A.ColumnBound q v) {v : ℕ → ℝ} (hv : Prescription d v)
    {w : Space → ℝ} (hw : Within (d.allowance Y) w) (he : A.response q (seed Y v w) = w)
    {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun v => d.allowance Y v * g (pt v)) mixed)
    (ht : ∀ x, ∫ u, A.L q x u * g (pt u) ∂mixed = -g x) :
    HasSum (fun n : ℕ => extend (localValue Y v w) n * g n) 0 := by
  let z := seed Y v w
  let H (i j : Space) := z i * A.L q (pt i) j * g (pt j)
  have hH : Integrable (Function.uncurry H) (mixed.prod mixed) :=
    A.product_integrable hc (hv.seed_within hw) hg hi
  have hl (i : Space) : ∫ j, H i j ∂mixed = z i * (-g (pt i)) := by
    simp only [H,mul_assoc,integral_const_mul,ht]
  have hr (j : Space) : ∫ i, H i j ∂mixed = w j * g (pt j) := by
    rw [← congrFun he j,response,← integral_mul_const]
  let F (u : Space) := (∫ i, H i u ∂mixed) - ∫ j, H u j ∂mixed
  have hin : Integrable F mixed := hH.integral_prod_right.sub hH.integral_prod_left
  have hz : ∫ u, F u ∂mixed = 0 := by
    exact (integral_sub hH.integral_prod_right hH.integral_prod_left).trans
      (sub_eq_zero.mpr (integral_integral_swap hH).symm)
  have h₁ (n : ℕ) : F (.inl n) = extend (localValue Y v w) n * g n := by
    unfold F
    rw [hr,hl,pt_nat,← seed_plus Y v w n]
    unfold z
    ring
  have h₂ (x : ℝ) : F (.inr x) = 0 := by
    unfold F
    rw [hr,hl]
    simp [z,seed]
  rw [mixed_integral hin] at hz
  simp only [h₂,integral_zero,add_zero] at hz
  simpa only [h₁,hz] using (show HasSum (fun n : ℕ => F (.inl n)) 0 from
    hz ▸ (mixed_sum hin).hasSum)

end Selberg.Sampler
