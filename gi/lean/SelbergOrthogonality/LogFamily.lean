module

public import SelbergOrthogonality.LogMass
public import SelbergOrthogonality.Prescribe

@[expose] public section

/-! # Corollary 3.5 at every sufficiently large integer scale -/

noncomputable section
open Real Filter Finset
open scoped ComplexConjugate
namespace Selberg.LargeScale
open Selberg.Dyadic

def amplitudeAt (p : ℕ) := (band p:ℝ) ^ (39/2:ℝ)

theorem amplitudeAt_sq (p : ℕ) : amplitudeAt p ^ 2 = (band p:ℝ)^39 := by
  rw [amplitudeAt,← rpow_mul_natCast (by positivity),show (39/2:ℝ)*↑(2:ℕ) = ↑(39:ℕ) by norm_num,
    rpow_natCast]

def clipped (t : ℝ) (p : ℕ) :=
  if |t * amplitudeAt p| ≤ log p ^ 20 then t * amplitudeAt p else 0

theorem clipped_ok (L t : ℝ) : Admissible L (clipped t) := by
  intro p _ _
  unfold clipped
  split
  · assumption
  rw [abs_zero]; positivity

theorem clipped_eq (t : ℝ) : ∀ᶠ p : ℕ in atTop, p.Prime → clipped t p = t * amplitudeAt p := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (t^2*2^39)]
    with p ht hp
  have hj : (band p:ℝ) ≤ 2*log p := by
    have hl : 1/2 ≤ log 2 := by
      have he := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at he
      linarith
    linarith [(band_log hp).1,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (band p))]
  change t^2*2^39 ≤ log p at ht
  apply ite_eq_left
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,amplitudeAt_sq,← pow_mul]
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 39)
    (sq_nonneg t)
  rw [mul_pow,← mul_assoc] at he
  exact he.trans ((mul_le_mul_of_nonneg_right ht (pow_nonneg (log_natCast_nonneg p) _)).trans
    (le_of_eq (pow_succ' _ 39).symm))

theorem Values.log_pair (h : PrimeError) {L t v : ℝ} {a b : Coeff}
    (ha : Values L (clipped t) a) (hb : Values L (clipped v) b) :
    PairAsymptotic a b (t*v) (fun x => log (log x)) := by
  let δ (p : ℕ) := if p.Prime then a p * conj (b p) / (p:ℂ) -
    ↑(t*v * (if prescribedPrime p then (band p:ℝ)^39 / (p:ℝ) else 0)) else 0
  have hd : Summable δ := by
    apply Summable.of_norm_bounded_eventually_nat ordinary_sq_summable
    filter_upwards [clipped_eq t,clipped_eq v,tendsto_natCast_atTop_atTop.eventually_ge_atTop (Y L)]
      with p ht hv hy
    unfold δ
    split
    next hp =>
      by_cases hs : prescribedPrime p
      · rw [ite_eq_left hs,ha.prescribed p hs hy,hb.prescribed p hs hy,ht hp,hv hp,
          Complex.conj_ofReal,← amplitudeAt_sq]
        push_cast
        rw [show (↑t * ↑(amplitudeAt p) * (↑v * ↑(amplitudeAt p)) / (p:ℂ) -
          ↑t * ↑v * (↑(amplitudeAt p) ^ 2 / (p:ℂ))) = 0 by ring,norm_zero]
        positivity
      · rw [ite_eq_right hs,mul_zero,Complex.ofReal_zero,sub_zero,norm_div,norm_mul,
          RCLike.norm_conj,Complex.norm_natCast,sq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul (ha.other p hp hs) (hb.other p hp hs) (norm_nonneg _) (ordinary_nonneg _))
          (by positivity)
    next => rw [norm_zero]; positivity
  obtain ⟨B,hB⟩ := harmonic_asymptotic h
  refine ⟨(∑' p, ‖δ p‖) + |t*v| * B,?_⟩
  filter_upwards [hB] with x hx
  apply (norm_sub_le_norm_sub_add_norm_sub _ (↑(t*v*Selberg.Dyadic.harmonic x):ℂ) _).trans
  apply add_le_add
  · have he : corr a b x - ↑(t*v*Selberg.Dyadic.harmonic x) = ∑ p ∈ primesTo x, δ p := by
      rw [corr,Selberg.Dyadic.harmonic,mul_sum,Complex.ofReal_sum,← sum_sub_distrib]
      exact sum_congr rfl fun p hp => (ite_eq_left (mem_primesTo.mp hp).1).symm
    rw [he]
    exact (norm_sum_le _ _).trans (hd.norm.sum_le_tsum _ fun _ _ => norm_nonneg _)
  · rw [← Complex.ofReal_sub,← mul_sub,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

structure LogFamily (L : ℝ) (G : ℝ → Coeff) : Prop where
  constructed : ∃ hq : 0 < q L, ∀ t, Constructed .large hq (G t)
  values : ∀ t, Values L (clipped t) (G t)
  completion : ∀ t, Completed L (continuation (G t) Mode.large.k (q L))
  pair : ∀ t v, PairAsymptotic (G t) (G v) (t*v) (fun x => log (log x))

theorem log_family (h : PrimeError) : ∀ᶠ L : ℕ in atTop, ∃ G, LogFamily L G := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (prescribe h)] with L ⟨hq,hL⟩
  choose G hG hv hΛ using (fun t => hL _ (clipped_ok _ t))
  exact ⟨G,⟨hq,hG⟩,hv,hΛ,fun t v => (hv t).log_pair h (hv v)⟩

end Selberg.LargeScale
