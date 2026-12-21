module

public import SelbergOrthogonality.SmallDegree
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

/-! # Lower bounds from the local logarithms of a Dirichlet polynomial -/

noncomputable section
open Real Filter Finset Metric
open scoped Topology
namespace Selberg

def localSeries (a : Coeff) (p : ℕ) (z : ℂ) := ∑' j : ℕ, a (p^j) * z^j

def localLog (b : ℕ → ℂ) (z : ℂ) := ∑' j : ℕ, b (j+1) * z^(j+1)

theorem localSeries_diff {a : Coeff} {N : ℕ} (ha : ∀ n : ℕ, N < n → a n = 0)
    {p : ℕ} (hp : p.Prime) : Differentiable ℂ (localSeries a p) := by
  have he : localSeries a p = fun z : ℂ => ∑ j ∈ range N, a (p^j) * z^j := by
    funext z
    apply tsum_eq_sum
    intro j hj
    have h₁ : j < p^j := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
    rw [ha _ ((Nat.le_of_not_gt (mt mem_range.mpr hj)).trans_lt h₁),zero_mul]
  rw [he]
  apply Differentiable.fun_sum
  intro j _
  fun_prop

theorem localSeries_trivial {a : Coeff} {N : ℕ} (ha : ∀ n : ℕ, N < n → a n = 0)
    (h₁ : a 1 = 1) {p : ℕ} (hn : N < p) (z : ℂ) :
    localSeries a p z = 1 := by
  unfold localSeries
  rw [tsum_eq_single 0]
  · simp [h₁]
  intro j hj
  rw [ha _ (hn.trans_le (Nat.le_self_pow hj _)),zero_mul]

theorem log_radius {p : ℕ} (hp : p.Prime) {θ C : ℝ} (ht : θ < 1/2) (hC : 0 < C)
    {b : ℕ → ℂ} (hb : ∀ j : ℕ, 0 < j → ‖b j‖ ≤ C * (p:ℝ)^((j:ℝ)*θ)) :
    ∃ ρ M : ℝ, (p:ℝ)^(-(1/2:ℝ)) < ρ ∧ DifferentiableOn ℂ (localLog b) (ball 0 ρ) ∧
      ∀ z ∈ ball (0:ℂ) ρ, ‖localLog b z‖ ≤ M := by
  have hp' : 1 < (p:ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp₀ : 0 < (p:ℝ) := zero_lt_one.trans hp'
  have hgap := rpow_lt_rpow_of_exponent_lt hp' (neg_lt_neg ht)
  rw [rpow_neg hp₀.le θ] at hgap
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hgap
  have hρ₀ := (rpow_pos_of_pos hp₀ _).trans hρ
  let q := (p:ℝ)^θ * ρ
  have hq : 0 < q := mul_pos (rpow_pos_of_pos hp₀ _) hρ₀
  have hq' : q < 1 := by
    unfold q
    exact (mul_lt_mul_of_pos_left hρ' (rpow_pos_of_pos hp₀ _)).trans_eq
      (mul_inv_cancel₀ (rpow_pos_of_pos hp₀ _).ne')
  let u (j : ℕ) := C * q^(j+1)
  have hu : Summable u := by
    simp only [u,pow_succ]
    exact ((summable_geometric_of_lt_one hq.le hq').mul_right _).mul_left _
  let f (j : ℕ) (z : ℂ) := b (j+1) * z^(j+1)
  have hf (j : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) ρ) : ‖f j z‖ ≤ u j := by
    unfold f u q
    have hb' := hb (j+1) (Nat.succ_pos _)
    rw [mul_comm ((↑(j+1:ℕ)):ℝ),rpow_mul hp₀.le,rpow_natCast] at hb'
    rw [norm_mul,norm_pow,mul_pow,← mul_assoc]
    exact mul_le_mul hb' (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le _)
      (by positivity) (by positivity)
  exact ⟨ρ,∑' j, u j,hρ,
    Complex.differentiableOn_tsum_of_summable_norm (F := f) hu
      (fun j => by unfold f; fun_prop) isOpen_ball hf,
    fun z hz => tsum_of_norm_bounded hu.hasSum fun j => hf j z hz⟩

theorem localSeries_lower {a : Coeff} {N : ℕ} (ha : ∀ n : ℕ, N < n → a n = 0)
    (he : Euler a) {p : ℕ} (hp : p.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1/2 ≤ s.re → c ≤ ‖localSeries a p ((p:ℂ)^(-s))‖ := by
  obtain ⟨θ,C,hθ,hC,he⟩ := he
  obtain ⟨b,_,hb,hl⟩ := he p hp
  obtain ⟨ρ,M,hρ,hd,hm⟩ := log_radius hp hθ hC hb
  have hp' : 1 < (p:ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp₀ := zero_lt_one.trans hp'
  have hρ₀ := (rpow_pos_of_pos hp₀ _).trans hρ
  have hh : localSeries a p =ᶠ[𝓝 (0:ℂ)] fun z => Complex.exp (localLog b z) := by
    filter_upwards [ball_mem_nhds (0:ℂ) (inv_pos.mpr hp₀)] with z hz
    obtain ⟨l,h₁,h₂⟩ := hl z (mem_ball_zero_iff.mp hz)
    unfold localSeries localLog
    rw [h₁.tsum_eq,h₂.tsum_eq]
  have hfull := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((localSeries_diff ha hp).differentiableOn.analyticOnNhd isOpen_ball)
      (hd.cexp.analyticOnNhd isOpen_ball)
      (convex_ball _ _).isPreconnected (mem_ball_self hρ₀) hh
  refine ⟨exp (-M),exp_pos _,fun s hs => ?_⟩
  have hz : (p:ℂ)^(-s) ∈ ball (0:ℂ) ρ := by
    rw [mem_ball_zero_iff,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp₀,
      Complex.neg_re]
    exact (rpow_le_rpow_of_exponent_le hp'.le (neg_le_neg hs)).trans_lt hρ
  rw [hfull hz,Complex.norm_exp,exp_le_exp]
  exact (neg_le_neg (hm _ hz)).trans (neg_le.mpr ((neg_le_abs _).trans
    (Complex.abs_re_le_norm _)))

theorem localSeries_eval (a : Coeff) (p : ℕ) (s : ℂ) :
    localSeries a p ((p:ℂ)^(-s)) = ∑' j : ℕ, LSeries.term a s (p^j) := by
  unfold localSeries
  apply tsum_congr
  intro j
  rw [LSeries.term_def₀ (show a 0 = 0 by simp),Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]

theorem polynomial_lower {a : Coeff} {N : ℕ} (ha : ∀ n : ℕ, N < n → a n = 0)
    (hm : a.IsMultiplicative) (he : Euler a) (hs : Everywhere a) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 1/2 ≤ s.re → c ≤ ‖LSeries a s‖ := by
  classical
  let u : Finset Nat.Primes := ((Set.finite_Iic N).preimage
    (f := fun p : Nat.Primes => p.val) (fun _ _ _ _ h => Subtype.ext h)).toFinset
  choose c hc hh using fun p : Nat.Primes => localSeries_lower ha he p.property
  refine ⟨∏ p ∈ u, c p, prod_pos (fun p _ => hc p),fun s h => ?_⟩
  let P := fun p : Nat.Primes => localSeries a p.val ((p.val:ℂ)^(-s))
  have hp : HasProd P (LSeries a s) := by
    have ht : Summable (LSeries.term a s) := hs s
    exact (hasProd_of_LSeries hm (s := s) ht.hasSum).congr_fun fun p => localSeries_eval _ _ _
  have hprod : HasProd P (∏ p ∈ u, P p) := by
    apply hasProd_prod_of_ne_finset_one
    intro p hp
    have hn : N < p.val := by simpa [u] using hp
    exact localSeries_trivial ha hm.map_one hn _
  rw [hp.unique hprod,norm_prod]
  exact prod_le_prod₀ (fun p _ => (hc p).le) (fun p _ => hh p s h)

end Selberg
