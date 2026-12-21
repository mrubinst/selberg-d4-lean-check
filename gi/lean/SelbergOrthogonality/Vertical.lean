module

public import SelbergOrthogonality.Definitions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! # Polynomial bounds on vertical lines -/

noncomputable section
open Real Filter Finset
namespace Selberg

def Upper (f : ℝ → ℂ) (u : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖f t‖ ≤ C * (1 + |t|) ^ u

def Lower (f : ℝ → ℂ) (l : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop, (1 + |t|) ^ l ≤ C * ‖f t‖

variable {f g : ℝ → ℂ} {u v : ℝ}

theorem Upper.mono (h : Upper f u) (hu : u ≤ v) : Upper f v := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun t => (h t).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _)) hu) hC.le)⟩

theorem Lower.mono (h : Lower f u) (hu : v ≤ u) : Lower f v := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono fun _ ht =>
    (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _)) hu).trans ht⟩

theorem Upper.mul (hf : Upper f u) (hg : Upper g v) :
    Upper (fun t => f t * g t) (u+v) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_pos hC hD,fun t => ?_⟩
  rw [norm_mul,rpow_add (by positivity : 0 < 1 + |t|),mul_mul_mul_comm C D]
  exact mul_le_mul (hf t) (hg t) (norm_nonneg _) (by positivity)

theorem Lower.mul (hf : Lower f u) (hg : Lower g v) :
    Lower (fun t => f t * g t) (u+v) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hf,hg] with t ht ht'
  rw [norm_mul,rpow_add (by positivity : 0 < 1 + |t|),mul_mul_mul_comm C D]
  exact mul_le_mul ht ht' (by positivity) (by positivity)

theorem Upper.prod {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Upper (F i) (a i)) :
    Upper (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Lower.prod {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Lower (F i) (a i)) :
    Lower (fun t => ∏ i ∈ s, F i t) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Lower.le_upper (hf : Lower f u) (hg : Upper f v) : u ≤ v := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,_,hg⟩ := hg
  by_contra! h
  have ht : Tendsto (fun t : ℝ => (1 + |t|) ^ (u-v)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr h)).comp
      (tendsto_atTop_mono (fun t => (le_abs_self t).trans (le_add_of_nonneg_left zero_le_one))
        tendsto_id)
  obtain ⟨t,h₁,h₂⟩ := (hf.and (ht.eventually (eventually_gt_atTop (C*D)))).exists
  rw [rpow_sub (by positivity : 0 < 1 + |t|),lt_div_iff₀ (by positivity),mul_assoc] at h₂
  exact h₂.not_ge (h₁.trans (mul_le_mul_of_nonneg_left (hg t) hC.le))

def vertical (z : ℂ) (a t : ℝ) : ℂ := z + (↑(a*t) : ℂ) * Complex.I

@[simp] theorem vertical_re (z : ℂ) (a t : ℝ) : (vertical z a t).re = z.re := by
  simp [vertical]

@[simp] theorem vertical_im (z : ℂ) (a t : ℝ) : (vertical z a t).im = z.im + a*t := by
  simp [vertical]

theorem vertical_upper (z : ℂ) (a : ℝ) : Upper (vertical z a) 1 := by
  refine ⟨1 + ‖z‖ + |a|,by positivity, fun t => ?_⟩
  rw [rpow_one]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,abs_mul]
  nlinarith [mul_nonneg (norm_nonneg z) (abs_nonneg t),abs_nonneg a,abs_nonneg t]

theorem vertical_lower (z : ℂ) {a : ℝ} (ha : 0 < a) : Lower (vertical z a) 1 := by
  refine ⟨2/a,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop ((a-2*z.im)/a),eventually_ge_atTop 0] with t ht ht'
  rw [rpow_one, abs_of_nonneg ht', div_mul_eq_mul_div,le_div_iff₀ ha]
  have hh := (le_abs_self _).trans (Complex.abs_im_le_norm (vertical z a t))
  rw [vertical_im] at hh
  linarith [(div_le_iff₀ ha).mp ht]

end Selberg
