import SelbergD4.Params

/-!
# A finitary form of the bound `‖c‖_pr ≤ M` (7.6)

`PB f M` says `|f n| ≤ M` for all `n` and every finite partial sum of `∑ |f n| n^{-κ}` is `≤ M`.
It implies `WSummable f`, `wnorm f ≤ M`, `prnorm f ≤ M`, is preserved under sums and under
pointwise limits, which is all the successive approximation of Proposition 9.1 needs.
-/

noncomputable section
open Real Filter Topology

namespace SD4

/-- `‖f‖_pr ≤ M`, in a form closed under pointwise limits. -/
def PB (f : ℕ → ℝ) (M : ℝ) : Prop :=
  (∀ n, |f n| ≤ M) ∧ ∀ s : Finset ℕ, ∑ n ∈ s, |f n| * (n : ℝ) ^ (-κ) ≤ M

lemma wterm_nonneg (f : ℕ → ℝ) (n : ℕ) : 0 ≤ |f n| * (n : ℝ) ^ (-κ) :=
  mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)

lemma wnorm_nonneg (f : ℕ → ℝ) : 0 ≤ wnorm f :=
  tsum_nonneg fun n => wterm_nonneg f n

lemma prnorm_nonneg (f : ℕ → ℝ) : 0 ≤ prnorm f :=
  (wnorm_nonneg f).trans (le_max_right _ _)

lemma innorm_nonneg (f : ℕ → ℝ) : 0 ≤ innorm f :=
  add_nonneg (wnorm_nonneg f)
    (Real.iSup_nonneg fun _ => mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))

namespace PB

lemma mono {f : ℕ → ℝ} {M M' : ℝ} (h : PB f M) (hM : M ≤ M') : PB f M' :=
  ⟨fun n => (h.1 n).trans hM, fun s => (h.2 s).trans hM⟩

lemma wsummable {f : ℕ → ℝ} {M : ℝ} (h : PB f M) : WSummable f :=
  summable_of_sum_le (fun n => wterm_nonneg f n) h.2

lemma wnorm_le {f : ℕ → ℝ} {M : ℝ} (h : PB f M) : wnorm f ≤ M :=
  Real.tsum_le_of_sum_le (fun n => wterm_nonneg f n) h.2

lemma prnorm_le {f : ℕ → ℝ} {M : ℝ} (h : PB f M) : prnorm f ≤ M :=
  max_le (ciSup_le h.1) h.wnorm_le

lemma nonneg {f : ℕ → ℝ} {M : ℝ} (h : PB f M) : 0 ≤ M :=
  (abs_nonneg _).trans (h.1 0)

lemma add {f g : ℕ → ℝ} {M M' : ℝ} (hf : PB f M) (hg : PB g M') :
    PB (fun n => f n + g n) (M + M') := by
  refine ⟨fun n => (abs_add_le _ _).trans (add_le_add (hf.1 n) (hg.1 n)), fun s => ?_⟩
  calc ∑ n ∈ s, |f n + g n| * (n : ℝ) ^ (-κ)
      ≤ ∑ n ∈ s, (|f n| * (n : ℝ) ^ (-κ) + |g n| * (n : ℝ) ^ (-κ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ M + M' := by rw [Finset.sum_add_distrib]; exact add_le_add (hf.2 s) (hg.2 s)

lemma sub_comm {f g : ℕ → ℝ} {M : ℝ} (h : PB (fun n => f n - g n) M) :
    PB (fun n => g n - f n) M := by
  refine ⟨fun n => ?_, fun s => ?_⟩
  · rw [abs_sub_comm]; exact h.1 n
  · simpa only [abs_sub_comm] using h.2 s

lemma zero : PB (fun _ => 0) 0 :=
  ⟨fun _ => by simp, fun s => by simp⟩

/-- Pointwise limits. -/
lemma of_tendsto {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {M : ℝ}
    (hF : ∀ n, Tendsto (fun k => F k n) atTop (𝓝 (f n))) (hM : ∀ᶠ k in atTop, PB (F k) M) :
    PB f M := by
  refine ⟨fun n => ?_, fun s => ?_⟩
  · exact le_of_tendsto ((hF n).abs) (hM.mono fun k hk => hk.1 n)
  · have : Tendsto (fun k => ∑ n ∈ s, |F k n| * (n : ℝ) ^ (-κ)) atTop
        (𝓝 (∑ n ∈ s, |f n| * (n : ℝ) ^ (-κ))) :=
      tendsto_finsetSum s fun n _ => ((hF n).abs).mul_const _
    exact le_of_tendsto this (hM.mono fun k hk => hk.2 s)

/-- Conversely, a weighted-summable sequence with the two bounds. -/
lemma of_bounds {f : ℕ → ℝ} {M : ℝ} (hs : WSummable f) (h1 : ∀ n, |f n| ≤ M)
    (h2 : wnorm f ≤ M) : PB f M :=
  ⟨h1, fun s => (hs.sum_le_tsum s fun n _ => wterm_nonneg f n).trans h2⟩

end PB

lemma admissible_iff {Y : ℕ} {δ : ℝ} {c : ℕ → ℝ} :
    Admissible Y δ c ↔ (∀ n, c n ≠ 0 → n.Prime ∧ Y < n) ∧ PB c δ := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, PB.of_bounds h2 h3 h4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2.wsummable, h2.1, h2.wnorm_le⟩

/-- The difference of two trials is bounded by its `pr`-norm. -/
lemma PB_prnorm_sub {Y : ℕ} {δ : ℝ} {c c' : ℕ → ℝ} (hc : Admissible Y δ c)
    (hc' : Admissible Y δ c') : PB (fun n => c n - c' n) (prnorm fun n => c n - c' n) := by
  have hB : BddAbove (Set.range fun n => |c n - c' n|) :=
    ⟨2 * δ, by
      rintro _ ⟨n, rfl⟩
      calc |c n - c' n| ≤ |c n| + |c' n| := abs_sub _ _
        _ ≤ 2 * δ := by linarith [hc.2.2.1 n, hc'.2.2.1 n]⟩
  have hs : WSummable fun n => c n - c' n := by
    refine Summable.of_nonneg_of_le (fun n => wterm_nonneg (fun n => c n - c' n) n) (fun n => ?_)
      (hc.2.1.add hc'.2.1)
    simp only
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (rpow_nonneg (Nat.cast_nonneg _) _)
  exact PB.of_bounds hs (fun n => (le_ciSup hB n).trans (le_max_left _ _)) (le_max_right _ _)

end SD4
