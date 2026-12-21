module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The radial Fourier kernel

We use the entire power series J(k,v) = ∑ (-v)^m/(m! Γ(k+m)).
In this normalization differentiation increases the order by one. An
energy inequality gives the polynomial decay needed for interpolation.
-/

noncomputable section
open Real Filter
namespace Selberg

def jt (k : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  (-v)^m / ((m.factorial:ℝ) * Gamma (k+m))

def J (k v : ℝ) : ℝ := ∑' m : ℕ, jt k m v

theorem jt_summable {k : ℝ} (hk : 0 < k) (v : ℝ) : Summable fun m => jt k m v := by
  have hl (m : ℕ) : Gamma (k+1) ≤ Gamma (k+(m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one (by positivity : k+(m:ℝ)+1 ≠ 0)]
      exact ih.trans (le_mul_of_one_le_left (Gamma_pos_of_pos (by positivity)).le
        (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]))
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_pow_div_factorial |v|).div_const (Gamma (k+1)))
  filter_upwards [eventually_ge_atTop 1] with m hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [jt, norm_div,norm_pow,norm_neg,Real.norm_eq_abs,
    norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Gamma_pos_of_pos (by positivity)).le),
    ← div_div]
  apply div_le_div_of_nonneg_left (by positivity) (Gamma_pos_of_pos (by positivity))
  rw [Nat.cast_succ,← add_assoc]
  exact hl _

theorem J_eq {k : ℝ} (hk : 0 < k) (v : ℝ) :
    J k v = 1 / Gamma k + ∑' m : ℕ, jt k (m+1) v := by
  rw [J, (jt_summable hk v).tsum_eq_zero_add]
  simp [jt]

@[simp] theorem J_zero {k : ℝ} (hk : 0 < k) : J k 0 = 1 / Gamma k := by
  simp [J_eq hk,jt]

theorem jt_deriv (k : ℝ) (m : ℕ) (v : ℝ) :
    HasDerivAt (jt k (m+1)) (-jt (k+1) m v) v := by
  have hd := (((hasDerivAt_id' v).neg).fun_pow (m+1)).div_const
    (((m+1).factorial:ℝ) * Gamma (k+↑(m+1:ℕ)))
  convert hd using 1
  · rfl
  rw [jt, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel,
    show k+1+(m:ℝ) = k+(m+1:ℝ) by ring]
  rw [show ((m:ℝ)+1)*(m.factorial:ℝ)*Gamma (k+(m+1:ℝ)) =
    ((m:ℝ)+1)*((m.factorial:ℝ)*Gamma (k+(m+1:ℝ))) by ring]
  simp only [Pi.neg_apply]
  rw [show ((m:ℝ)+1)*(-v)^m * (-1) = ((m:ℝ)+1)*(-(-v)^m) by ring,
    mul_div_mul_left _ _ (by positivity : (m:ℝ)+1 ≠ 0), neg_div]

theorem J_deriv {k : ℝ} (hk : 0 < k) (v : ℝ) :
    HasDerivAt (J k) (-J (k+1) v) v := by
  let R := |v|+1
  have hR : v ∈ Set.Ioo (-R) R := by
    rw [Set.mem_Ioo]; unfold R; constructor <;> linarith [le_abs_self v,neg_le_abs v]
  have hk' : 0 < k+1 := by linarith
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun m => jt k (m+1)) (g' := fun m x => -jt (k+1) m x)
    (jt_summable hk' R).norm isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun m x _ => jt_deriv k m x) (fun m x hx => by
      have he : |x| ≤ |R| := (abs_le.mpr ⟨hx.1.le,hx.2.le⟩).trans (le_abs_self _)
      rw [norm_neg,jt,jt,norm_div,norm_div,norm_pow,norm_pow,norm_neg,norm_neg,
        Real.norm_eq_abs,Real.norm_eq_abs]
      gcongr
      exact he) hR ((summable_nat_add_iff 1).mpr (jt_summable hk v)) hR
  rw [tsum_neg] at h
  exact (h.const_add (1 / Gamma k)).congr_of_eventuallyEq (Eventually.of_forall (J_eq hk))

theorem jt_recurrence {k : ℝ} (hk : 0 < k) (m : ℕ) (v : ℝ) :
    k * jt (k+1) (m+1) v - jt k (m+1) v = v * jt (k+1+1) m v := by
  simp only [jt, Nat.factorial_succ,Nat.cast_succ,Nat.cast_mul,pow_succ]
  rw [show k+1+(m+1:ℝ) = k+((m:ℝ)+1)+1 by ring,
    show k+1+1+(m:ℝ) = k+((m:ℝ)+1)+1 by ring, Gamma_add_one (by positivity)]
  have hg := Gamma_pos_of_pos (show 0 < k+((m:ℝ)+1) by positivity)
  field_simp
  ring

theorem J_recurrence {k : ℝ} (hk : 0 < k) (v : ℝ) :
    k * J (k+1) v - J k v = v * J (k+1+1) v := by
  have hk' : 0 < k+1 := by linarith
  have he : k*(1 / Gamma (k+1)) = 1 / Gamma k := by
    rw [Gamma_add_one hk.ne']
    have := Gamma_pos_of_pos hk
    field_simp
  rw [J_eq hk',J_eq hk,mul_add,he,add_sub_add_left_eq_sub]
  have h₁ := (summable_nat_add_iff 1).mpr (jt_summable hk' v)
  have h₂ := (summable_nat_add_iff 1).mpr (jt_summable hk v)
  have h₃ := jt_summable (show 0 < k+1+1 by linarith) v
  rw [← h₁.tsum_mul_left, ← (h₁.mul_left k).tsum_sub h₂, J, ← h₃.tsum_mul_left]
  exact tsum_congr fun m => jt_recurrence hk m v

def energy (k v : ℝ) := J k v ^ 2 + v * J (k+1) v ^ 2

theorem energy_deriv {k : ℝ} (hk : 0 < k) (v : ℝ) :
    HasDerivAt (energy k) ((1-2*k)*J (k+1) v ^ 2) v := by
  have h := ((J_deriv hk v).fun_pow 2).add
    ((hasDerivAt_id' v).mul ((J_deriv (show 0 < k+1 by linarith) v).fun_pow 2))
  convert h using 1
  · rfl
  · norm_num
    linarith only [congrArg (fun z => z * J (k+1) v) (J_recurrence hk v)]

theorem energy_bound {k : ℝ} (hk : 1/2 ≤ k) {v : ℝ} (hv : 0 ≤ v) :
    energy k v ≤ (1 / Gamma k)^2 := by
  have hk' : 0 < k := by linarith
  have ha : Antitone (energy k) := by
    apply antitone_of_deriv_nonpos (fun x => (energy_deriv hk' x).differentiableAt)
    intro x
    rw [(energy_deriv hk' x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  simpa [energy, J_zero hk'] using ha hv

def JDecay (k r : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ^ r * |J k v| ≤ C

theorem JDecay.zero {k : ℝ} (hk : 1/2 ≤ k) : JDecay k 0 := by
  have hg := Gamma_pos_of_pos (show 0 < k by linarith)
  refine ⟨1 / Gamma k, by positivity, fun v hv => ?_⟩
  rw [rpow_zero, one_mul]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg hv.le (sq_nonneg _))) (energy_bound hk hv.le)

theorem JDecay.half {k : ℝ} (hk : 1/2 ≤ k) : JDecay (k+1) (1/2) := by
  have hg := Gamma_pos_of_pos (show 0 < k by linarith)
  refine ⟨1 / Gamma k, by positivity, fun v hv => ?_⟩
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,← sqrt_eq_rpow, sq_sqrt hv.le, sq_abs]
  exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) (energy_bound hk hv.le)

theorem JDecay.step {k r : ℝ} (hk : 0 < k) (h : JDecay k r) (h' : JDecay (k+1) r) :
    JDecay (k+1+1) (r+1) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  refine ⟨k*D+C, by positivity, fun v hv => ?_⟩
  rw [rpow_add hv,rpow_one,mul_assoc] 
  calc
    _ = v^r * |k * J (k+1) v - J k v| := by
      rw [J_recurrence hk,abs_mul, abs_of_pos hv]
    _ ≤ v^r * (|k * J (k+1) v| + |J k v|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos hk,mul_add,mul_left_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left (h' v hv) hk.le) (h v hv)

theorem J_decay (n : ℕ) {r k : ℝ} (hr : r = 0 ∨ r = 1/2)
    (hk : 2*((n:ℝ)+r)+1/2 ≤ k) : JDecay k (n+r) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero,zero_add]
    rcases hr with rfl|rfl
    · exact JDecay.zero (by simpa using hk)
    · norm_num at hk
      simpa using JDecay.half (k := k-1) (by linarith)
  | succ n ih =>
    rw [Nat.cast_succ] at hk ⊢
    have hn := Nat.cast_nonneg (α := ℝ) n
    have hr' : 0 ≤ r := by rcases hr with rfl|rfl <;> norm_num
    have h := (ih (k := k-2) (by linarith)).step (by linarith) (ih (by linarith))
    rwa [show k-2+1+1 = k by ring,show (n:ℝ)+r+1 = n+1+r by ring] at h

theorem J_differentiable {k : ℝ} (hk : 0 < k) : Differentiable ℝ (J k) :=
  fun v => (J_deriv hk v).differentiableAt

theorem deriv_J {k : ℝ} (hk : 0 < k) : deriv (J k) = -J (k+1) :=
  funext fun v => (J_deriv hk v).deriv

theorem J_smooth {k : ℝ} (hk : 0 < k) (n : ℕ) : ContDiff ℝ n (J k) := by
  induction n generalizing k with
  | zero => simpa only [Nat.cast_zero,contDiff_zero] using (J_differentiable hk).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,deriv_J hk]
    exact ⟨J_differentiable hk,by simp,(ih (by linarith : 0 < k+1)).neg⟩

theorem J_iterated {k : ℝ} (hk : 0 < k) (n : ℕ) (v : ℝ) :
    |iteratedDeriv n (J k) v| = |J (k+n) v| := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',deriv_J hk,iteratedDeriv_neg,abs_neg,ih (by linarith),
      Nat.cast_succ, show k+1+(n:ℝ) = k+(n+1:ℝ) by ring]

end Selberg
