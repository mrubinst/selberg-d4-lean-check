module

public import SelbergOrthogonality.Moment
public import SelbergOrthogonality.Amplitude
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! # Partial summation in one dyadic interval -/

noncomputable section
open Real Filter Finset
namespace Selberg.Dyadic

/-- A bound on all partial sums gives the same bound times the first weight. -/
theorem weighted_error {A B : ℕ} (hAB : A ≤ B) {f : ℕ → ℝ} {w : ℝ → ℝ} {C : ℝ}
    (hf : ∀ n, A ≤ n → n ≤ B → |∑ i ∈ Ioc A n, f i| ≤ C)
    (hw : AntitoneOn w (Set.Ici A)) (hn : 0 ≤ w B) :
    |∑ i ∈ Ioc A B, f i * w i| ≤ C * w A := by
  let S (n : ℕ) := ∑ i ∈ Ioc A n, f i
  let T (n : ℕ) := ∑ i ∈ Ioc A n, f i * w i
  have hr (n : ℕ) (ha : A ≤ n) (hb : n ≤ B) : |T n - S n * w n| ≤ C * (w A - w n) := by
    induction n,ha using Nat.le_induction with
    | base => simp [S,T]
    | succ n h ih =>
      have hnb := (Nat.le_succ _).trans hb
      have hm := hw (show (A:ℝ) ≤ n by exact_mod_cast h)
        (show (A:ℝ) ≤ (↑(n+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ_of_le h)
        (Nat.cast_le.mpr (Nat.le_succ n))
      have he : T (n+1) - S (n+1) * w (n+1:ℕ) =
          T n - S n * w n + S n * (w n - w (n+1:ℕ)) := by
        unfold T S
        rw [sum_Ioc_succ_top h,sum_Ioc_succ_top h]
        ring
      rw [he]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hm)]
      exact (add_le_add (ih hnb) (mul_le_mul_of_nonneg_right (hf n h hnb)
        (sub_nonneg.mpr hm))).trans (le_of_eq (by ring))
  have hh := abs_sub_abs_le_abs_sub (T B) (S B * w B)
  rw [abs_mul,abs_of_nonneg hn] at hh
  have hs : |S B| * w B ≤ C * w B := mul_le_mul_of_nonneg_right (hf B hAB le_rfl) hn
  change |T B| ≤ _
  linarith only [hh,hr B hAB le_rfl,hs]

/-- Integral comparison, written using increments of an antiderivative. -/
theorem sum_error {A B : ℕ} (hAB : A ≤ B) {w g : ℝ → ℝ}
    (hw : AntitoneOn w (Set.Ici A)) (hn : 0 ≤ w B)
    (hg : ∀ x : ℝ, A ≤ x → HasDerivAt g (w x) x) :
    |(∑ i ∈ Ioc A B, w i) - (g B - g A)| ≤ w A := by
  have h (n : ℕ) (ha : A ≤ n) :
      0 ≤ g n - g A - ∑ i ∈ Ioc A n, w i ∧
      g n - g A - ∑ i ∈ Ioc A n, w i ≤ w A - w n := by
    induction n,ha using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      have ha : (A:ℝ) ≤ n := by exact_mod_cast h
      have hn : (n:ℝ) < (↑(n+1:ℕ) : ℝ) := by simp
      obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope g w hn
        (fun x hx => (hg _ (ha.trans hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hg _ (ha.trans hx.1.le))
      rw [show ((↑(n+1:ℕ):ℝ) - n) = 1 by simp,div_one] at he
      have hl := hw (ha.trans hc.1.le) (ha.trans hn.le) hc.2.le
      have hu := hw ha (ha.trans hc.1.le) hc.1.le
      rw [sum_Ioc_succ_top h]
      constructor <;> linarith only [hl,hu,he,ih.1,ih.2]
  obtain ⟨hl,hu⟩ := h B hAB
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hn]

theorem window_Ioc (A B : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ window A B, f p = ∑ p ∈ Ioc A B, if p.Prime then f p else 0 := by
  rw [← sum_filter]
  have he : window A B = (Ioc A B).filter Nat.Prime := by
    ext p
    simp only [mem_window,mem_filter,mem_Ioc,Nat.cast_lt,Nat.cast_le]
    aesop
  rw [he]

theorem band_window {j n p : ℕ} (hj : 1 ≤ j) (hn : n ≤ 2^(j+1))
    (hp : p ∈ window (↑(2^j:ℕ)) n) : band p = j := by
  obtain ⟨hp,ha,hb⟩ := mem_window.mp hp
  refine (band_spec hp.ne_zero).mpr ⟨(Nat.cast_lt.mp ha).le,?_⟩
  have h := (Nat.cast_le.mp hb).trans hn
  exact lt_of_le_of_ne h (fun he => Nat.Prime.not_prime_pow (by omega : 2 ≤ j+1) (he ▸ hp))

theorem selected_error {j : ℕ} (hj : 1 ≤ j) {w : ℝ → ℝ}
    (hw : AntitoneOn w (Set.Ici (↑(2^j:ℕ)))) (hn : 0 ≤ w (↑(2^(j+1):ℕ))) :
    |(∑ p ∈ window (↑(2^j:ℕ)) (↑(2^(j+1):ℕ)), if prescribedPrime p then w p else 0) -
      (∑ p ∈ window (↑(2^j:ℕ)) (↑(2^(j+1):ℕ)), w p) / (j:ℝ)^39| ≤ w (↑(2^j:ℕ)) := by
  let f (p : ℕ) := (if prescribedPrime p then 1 else 0) - ((j:ℝ)^39)⁻¹
  let u (p : ℕ) := if p.Prime then f p else 0
  have hp (n : ℕ) (ha : 2^j ≤ n) (hb : n ≤ 2^(j+1)) :
      |∑ p ∈ Ioc (2^j) n, u p| ≤ 1 := by
    unfold u
    rw [← window_Ioc]
    have he := band_error 39 j (Nat.cast_le.mpr ha : (↑(2^j:ℕ):ℝ) ≤ n)
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) he
    intro p hp
    simp only [indicator,density,f,prescribedPrime,(mem_window.mp hp).1,band_window hj hb hp,
      ↓reduceIte]
    rfl
  have he := weighted_error (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ j)) hp hw hn
  rw [one_mul] at he
  rw [sum_div,← sum_sub_distrib,window_Ioc]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) he
  intro p _
  by_cases h : p.Prime <;> by_cases h' : prescribedPrime p <;>
    simp [u,f,h,h',mul_sub,div_eq_mul_inv,mul_comm]

theorem theta_error (h : PrimeError) :
    ∀ᶠ A : ℕ in atTop, ∀ n : ℕ, A ≤ n → n ≤ A*2 →
      |Chebyshev.theta n - Chebyshev.theta A - ((n:ℝ) - A)| ≤ 3 * (A:ℝ)^(7/10:ℝ) := by
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.def zero_lt_one)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop X] with A hA n ha hb
  have h₁ := hX _ hA
  have h₂ := hX _ (hA.trans (Nat.cast_le.mpr ha))
  rw [Real.norm_eq_abs,one_mul,norm_of_nonneg (by positivity)] at h₁ h₂
  have ht : (n:ℝ)^(7/10:ℝ) ≤ (A:ℝ)^(7/10:ℝ) * 2 := by
    apply (rpow_le_rpow (Nat.cast_nonneg n)
      (show (n:ℝ) ≤ (A:ℝ)*2 by exact_mod_cast hb) (by norm_num : (0:ℝ) ≤ 7/10)).trans
    rw [mul_rpow (by positivity) zero_le_two]
    exact mul_le_mul_of_nonneg_left (rpow_le_self_of_one_le one_le_two (by norm_num)) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,ht]

theorem prime_integral (h : PrimeError) :
    ∀ᶠ A : ℕ in atTop, ∀ (w g : ℝ → ℝ), AntitoneOn w (Set.Ici A) →
      0 ≤ w (↑(A*2:ℕ)) → (∀ x : ℝ, A ≤ x → HasDerivAt g (w x) x) →
      |(∑ p ∈ window A (↑(A*2:ℕ)), log p * w p) - (g (↑(A*2:ℕ)) - g A)| ≤
        (3 * (A:ℝ)^(7/10:ℝ) + 1) * w A := by
  filter_upwards [theta_error h] with A he w g hw hn hg
  have hab : A ≤ A*2 := by omega
  let f (p : ℕ) := (if p.Prime then log p else 0) - 1
  have ht (n : ℕ) (ha : A ≤ n) (hb : n ≤ A*2) :
      |∑ p ∈ Ioc A n, f p| ≤ 3 * (A:ℝ)^(7/10:ℝ) := by
    simp only [f,sum_sub_distrib,← window_Ioc,sum_window (fun p : ℕ => log p) (show (A:ℝ) ≤ n by exact_mod_cast ha),
      ← theta_eq,sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub ha,mul_one]
    exact he n ha hb
  have hr := weighted_error hab ht hw hn
  rw [window_Ioc,add_mul,one_mul]
  apply (abs_sub_le _ (∑ i ∈ Ioc A (A*2), w i) _).trans
  refine add_le_add ?_ (sum_error hab hw hn hg)
  rw [← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl ?_))) hr
  intro p _
  by_cases hp : p.Prime <;> simp [f,hp,sub_mul]

end Selberg.Dyadic
