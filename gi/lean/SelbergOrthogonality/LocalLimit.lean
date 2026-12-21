module

public import SelbergOrthogonality.SeriesLimit

@[expose] public section

/-! # Closedness of the local Euler identities and of factorizations -/

noncomputable section
open Real Filter
open scoped Topology
namespace Selberg.Selection

variable {ι : Type*} {U : Ultrafilter ι} {B : ℕ} {a : ι → Coeff} {b : Coeff}

theorem exponent_lt (hB : 0 < B) : exponent B < 1/2 :=
  sub_lt_self _ (by positivity)

theorem local_limit {p : ℕ} (hp : p.Prime) (hB : 0 < B)
    (ha : ∀ᶠ i in U.toFilter, LocalBounds B (a i) p)
    (h : UniformGrowth U a) (ht : CoeffLimit U a b) : LocalBounds B b p := by
  obtain ⟨d,hd⟩ := choose_eventually ha
  have hl (j : ℕ) (hj : 0 < j) := hd.mono fun _ hi => hi.2.1 j hj
  choose e he using fun j => bounded_limit (hl _ (Nat.succ_pos j))
  let c := fun j : ℕ => e (j-1)
  have hc (j : ℕ) (hj : 0 < j) : Tendsto (fun i => d i j) U.toFilter (𝓝 (c j)) := by
    cases j with
    | zero => omega
    | succ j => exact he j
  have hbd (j : ℕ) (hj : 0 < j) : ‖c j‖ ≤ B * (p:ℝ)^((j:ℝ) * exponent B) :=
    le_of_tendsto (hc j hj).norm (hl j hj)
  refine ⟨c,tendsto_nhds_unique_of_eventuallyEq (hc 1 one_pos) (ht p)
    (hd.mono fun _ hi => hi.1),hbd,?_⟩
  intro z hz
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  let r := (p:ℝ) * ‖z‖
  have hr : r < 1 := (mul_lt_mul_of_pos_left hz hp').trans_eq (mul_inv_cancel₀ hp'.ne')
  have hs := summable_geometric_of_lt_one (show 0 ≤ r by unfold r; positivity) hr
  have tl : Tendsto (fun i => localLog (d i) z) U.toFilter (𝓝 (localLog c z)) := by
    apply tendsto_tsum_of_dominated_convergence (f := fun i j => d i (j+1)*z^(j+1))
      (g := fun j => c (j+1)*z^(j+1)) (hs.mul_left (B:ℝ))
    · exact fun j => (hc _ (Nat.succ_pos j)).mul_const _
    filter_upwards [hd] with i hi j
    have hx : LogBound p (exponent B) B (d i) :=
      ⟨hp,exponent_lt hB,by positivity,hi.2.1⟩
    apply (hx.term_le j z).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hq : (p:ℝ)^exponent B * ‖z‖ ≤ r := mul_le_mul_of_nonneg_right
      (rpow_le_self_of_one_le (Nat.one_le_cast.mpr hp.one_le) (by linarith [exponent_lt hB]))
      (norm_nonneg _)
    exact (pow_le_pow_left₀ (by positivity) hq _).trans
      (pow_le_pow_of_le_one (by unfold r; positivity) hr.le j.le_succ)
  obtain ⟨C,hC⟩ := h 1 one_pos
  have bound (u : Coeff) (hu : ∀ n : ℕ, ‖u n‖ ≤ C * (n:ℝ)^(1:ℝ)) (j : ℕ) :
      ‖u (p^j)*z^j‖ ≤ C * r^j := by
    have h' := hu (p^j)
    rw [rpow_one,Nat.cast_pow] at h'
    rw [norm_mul,norm_pow,show r = (p:ℝ)*‖z‖ from rfl,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h' (by positivity)
  have ts := tendsto_tsum_of_dominated_convergence (f := fun i j => a i (p^j)*z^j)
    (g := fun j => b (p^j)*z^j) (hs.mul_left C) (fun j => (ht _).mul_const _)
    (hC.mono fun i hi => bound (a i) hi)
  refine ⟨_,localLog_sum (b := c) (θ := exponent B) (C := B)
    ⟨hp,exponent_lt hB,by positivity,hbd⟩ hz,?_⟩
  have eq := tendsto_nhds_unique_of_eventuallyEq ts tl.cexp (hd.mono fun i hi => by
    obtain ⟨l,h₁,h₂⟩ := hi.2.2 z hz
    exact h₂.tsum_eq.trans (congrArg Complex.exp h₁.tsum_eq.symm))
  rw [← eq]
  exact ((hs.mul_left C).of_norm_bounded (bound b (fun n =>
    le_of_tendsto (ht _).norm (hC.mono fun _ hi => hi n)))).hasSum

theorem CoeffLimit.mult (ht : CoeffLimit U a b)
    (h : ∀ᶠ i in U.toFilter, (a i).IsMultiplicative) : b.IsMultiplicative := by
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (ht 1) tendsto_const_nhds
    (h.mono fun _ hi => hi.map_one),?_⟩
  intro m n hm
  exact tendsto_nhds_unique_of_eventuallyEq (ht (m*n)) ((ht m).mul (ht n))
    (h.mono fun _ hi => hi.map_mul_of_coprime hm)

theorem CoeffLimit.mul {a' : ι → Coeff} {b' : Coeff}
    (ht : CoeffLimit U a b) (ht' : CoeffLimit U a' b') :
    CoeffLimit U (fun i => a i * a' i) (b*b') := by
  intro n
  simp only [ArithmeticFunction.mul_apply]
  exact tendsto_finsetSum _ (fun x _ => (ht x.1).mul (ht' x.2))

theorem CoeffLimit.prod {m : ℕ} {f : ι → Fin m → Coeff} {g : Fin m → Coeff}
    (ht : ∀ j, CoeffLimit U (fun i => f i j) (g j))
    (s : Finset (Fin m)) : CoeffLimit U (fun i => ∏ j ∈ s, f i j) (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact fun _ => tendsto_const_nhds
  | @insert j s hj ih => simp only [Finset.prod_insert hj]; exact (ht j).mul ih

theorem controlled_limit (hB : 0 < B) (ha : ∀ᶠ i in U.toFilter, Controlled B (a i))
    (h : UniformGrowth U a) (ht : CoeffLimit U a b) : Controlled B b := by
  have he := fun p hp => local_limit hp hB (ha.mono fun _ hi => hi.euler p hp) h ht
  have hc := analytic_limit hB (ha.mono fun _ hi => hi.analytic) h ht
  refine ⟨⟨ht.mult (ha.mono fun _ hi => hi.member.mult),h.ramanujan ht,
    ⟨exponent B,B,exponent_lt hB,by positivity,he⟩,?_⟩,hc,he,?_⟩
  · obtain ⟨A,g,_,hg,_⟩ := hc
    exact ⟨A,B,g,hg⟩
  · obtain ⟨n,hn⟩ := finite_choice (ha.mono fun _ hi => hi.nonconstant)
    exact ⟨n,hn.exists.choose_spec.1,ge_of_tendsto (ht _).norm (hn.mono fun _ hi => hi.2)⟩

end Selberg.Selection
