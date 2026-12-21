module

public import SelbergOrthogonality.Consequences
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.GCongr

@[expose] public section

/-! # Prescribing opposite prime values and the three estimates in (24) -/

noncomputable section
open Filter Finset Real
open scoped ComplexConjugate

namespace Selberg

def ordinary (p : ℕ) : ℝ := (log p ^ 3)⁻¹

theorem ordinary_nonneg (p : ℕ) : 0 ≤ ordinary p :=
  inv_nonneg.mpr (pow_nonneg (log_natCast_nonneg p) _)

theorem log_series (k : ℕ) (hk : 1 < k) :
    Summable (fun n : ℕ => (log n ^ k)⁻¹ / (n : ℝ)) := by
  apply (summable_condensed_iff_of_eventually_nonneg _ _).mp
  · refine ((summable_nat_pow_inv.mpr hk).mul_right (log 2 ^ k)⁻¹).congr ?_
    intro n
    simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow, mul_pow, mul_inv_rev]
    rw [mul_div_cancel₀ _ (by positivity), mul_comm]
  · filter_upwards with n
    exact div_nonneg (inv_nonneg.mpr (pow_nonneg (log_natCast_nonneg n) _)) (by positivity)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hn0 := log_pos hn'
    have hn1 := log_natCast_nonneg (n+1)
    gcongr
    all_goals omega

theorem ordinary_summable : Summable fun n => ordinary n / n := log_series 3 (by decide)

theorem ordinary_sq_summable : Summable fun n => ordinary n ^ 2 / n := by
  convert log_series 6 (by decide) using 1
  ext n
  simp only [ordinary, inv_pow, ← pow_mul]

/-- S already excludes the finitely many small primes. -/
def weight (S : Set ℕ) (x : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ primesTo x, if p ∈ S then log p ^ 40 / (p : ℝ) else 0

def Profile (S : Set ℕ) (a : Coeff) (e : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → (p ∈ S → a p = (↑(e * log p ^ 20) : ℂ)) ∧
    (p ∉ S → ‖a p‖ ≤ ordinary p)

theorem Profile.corr_bound {a b : Coeff} {e f : ℝ} {S : Set ℕ}
    (ha : Profile S a e) (hb : Profile S b f) (x : ℝ) :
    ‖corr a b x - ↑(e * f * weight S x)‖ ≤ ∑' p : ℕ, ordinary p ^ 2 / p := by
  classical
  refine le_trans ?_ (ordinary_sq_summable.sum_le_tsum (primesTo x)
    (fun p _ => div_nonneg (sq_nonneg _) (by positivity)))
  rw [corr, weight, mul_sum, Complex.ofReal_sum, ← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
  intro p hp
  have h := (mem_primesTo.mp hp).1
  by_cases hs : p ∈ S
  · rw [ite_eq_left hs, (ha _ h).1 hs, (hb _ h).1 hs, Complex.conj_ofReal]
    have he : (↑(e * log p ^ 20) : ℂ) * ↑(f * log p ^ 20) / p =
        ↑(e * f * (log p ^ 40 / (p : ℝ))) := by
      push_cast
      ring
    rw [he, sub_self, norm_zero]
    exact div_nonneg (sq_nonneg _) (by positivity)
  · rw [ite_eq_right hs, mul_zero, Complex.ofReal_zero, sub_zero, norm_div, norm_mul,
      RCLike.norm_conj, Complex.norm_natCast, sq]
    exact div_le_div_of_nonneg_right (mul_le_mul ((ha _ h).2 hs) ((hb _ h).2 hs)
      (norm_nonneg _) (ordinary_nonneg _)) (by positivity)

theorem Profile.diag_bound {a : Coeff} {e : ℝ} {S : Set ℕ}
    (ha : Profile S a e) (he : e * e = 1) (x : ℝ) :
    |diag a x - weight S x| ≤ ∑' p : ℕ, ordinary p ^ 2 / p := by
  have h := ha.corr_bound ha x
  rw [he, one_mul, corr_self, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

def LogMass (S : Set ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * log x ≤ weight S x ∧ weight S x ≤ C * log x

theorem Profile.estimates {a b : Coeff} {S : Set ℕ}
    (ha : Profile S a 1) (hb : Profile S b (-1)) (hs : LogMass S) :
    ∃ c C : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      (c * log x ≤ diag a x ∧ diag a x ≤ C * log x) ∧
      (c * log x ≤ diag b x ∧ diag b x ≤ C * log x) ∧
      (corr a b x).re ≤ -(c * log x) := by
  obtain ⟨c, C, hc, h⟩ := hs
  let B := ∑' p : ℕ, ordinary p ^ 2 / p
  refine ⟨c/2, C+c/2, half_pos hc, ?_⟩
  filter_upwards [h, (tendsto_log_atTop.const_mul_atTop (half_pos hc)).eventually_ge_atTop B]
    with x hx hB
  have h₁ := abs_le.mp (ha.diag_bound (by norm_num) x)
  have h₂ := abs_le.mp (hb.diag_bound (by norm_num) x)
  have h₃ := le_trans (Complex.abs_re_le_norm _) (ha.corr_bound hb x)
  rw [Complex.sub_re, Complex.ofReal_re, one_mul, neg_one_mul] at h₃
  change B ≤ c / 2 * log x at hB
  dsimp [B] at hB
  have h₄ := (abs_le.mp h₃).2
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩

theorem Profile.refutes {a b : Coeff} {S : Set ℕ}
    (ha : Profile S a 1) (hb : Profile S b (-1)) (hs : LogMass S)
    (fa : Factors a) (fb : Factors b) :
    (∀ k : ℝ, Tendsto (fun x => diag a x - k * log (log x)) atTop atTop ∧
      Tendsto (fun x => diag b x - k * log (log x)) atTop atTop) ∧
    (∃ P Q, BadPair P Q) ∧ ¬ IntegerMainTerm ∧ ¬ UnitMainTerm ∧ ¬ Orthogonality := by
  obtain ⟨c, C, hc, h⟩ := ha.estimates hb hs
  obtain ⟨P, Q, hp⟩ := extract_pair fa fb hc (h.mono fun _ hx => hx.2.2)
  exact ⟨fun k => ⟨diag_diverges hc (h.mono fun _ hx => hx.1.1) k,
    diag_diverges hc (h.mono fun _ hx => hx.2.1.1) k⟩, ⟨P, Q, hp⟩, hp.refutes⟩

end Selberg
