module

public import SelbergOrthogonality.BlockMain

@[expose] public section

/-! # The secondary term for the one-based prime enumeration -/

noncomputable section
open Real Filter Finset
namespace Selberg.Dyadic

theorem cubic_remainder (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |(1+x)^n - (1 + n*x + n*((n:ℝ)-1)/2*x^2)| ≤ C*x^3 := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨2*C + |(n:ℝ)*(n-1)/2|,by positivity,?_⟩
    intro x hx hx'
    have he : (1+x)^(n+1) - (1 + ↑(n+1:ℕ)*x + ↑(n+1:ℕ)*((↑(n+1:ℕ):ℝ)-1)/2*x^2) =
        (1+x)*((1+x)^n - (1 + n*x + n*((n:ℝ)-1)/2*x^2)) + n*((n:ℝ)-1)/2*x^3 := by
      rw [pow_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+x),
      abs_of_nonneg (by positivity : 0 ≤ x^3),add_mul (2*C),mul_assoc 2 C]
    exact add_le_add (mul_le_mul (by linarith) (h x hx hx') (abs_nonneg _) (by norm_num)) le_rfl

theorem log_quadratic {x : ℝ} (hx : 0 ≤ x) :
    |x - log (1+x)| ≤ x^2 := by
  have ha : 0 < 1+x := by positivity
  have hl : x - x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ ha]
    linarith [pow_nonneg hx 3]
  rw [abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos ha,one_sub_inv_le_log_of_pos ha,sq_nonneg x]

theorem binomial_log :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
      |((1+x)^40 - 1)/(40*x) - (1 + 39/2*log (1+x))| ≤ D*x^2 := by
  obtain ⟨C,hC,h⟩ := cubic_remainder 40
  refine ⟨C/40+39/2,by positivity,?_⟩
  intro x hx hx'
  have he := h x hx.le hx'
  rw [Nat.cast_ofNat] at he
  rw [add_mul]
  apply (abs_sub_le _ (1 + 39/2*x) _).trans
  apply add_le_add
  · rw [div_sub' (by positivity : 40*x ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < 40*x),div_le_iff₀ (by positivity)]
    rw [show (1+x)^40 - 1 - (40*x)*(1+39/2*x) =
        (1+x)^40 - (1 + 40*x + 40*(40-1)/2*x^2) by ring,
      show C/40*x^2*(40*x) = C*x^3 by ring]
    exact he
  · rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<39/2)]
    exact mul_le_mul_of_nonneg_left (log_quadratic hx.le) (by norm_num)

theorem integral_eq {j : ℕ} (hj : 1 ≤ j) :
    integralMain j = log 2 ^ 40 * (((1+(j:ℝ)⁻¹)^40 - 1)/(40*(j:ℝ)⁻¹)) := by
  have hj' : 0 < (j:ℝ) := by positivity
  rw [integralMain,show 1+(j:ℝ)⁻¹ = (j+1:ℝ)/j by field_simp,div_pow]
  generalize ((j:ℝ)+1)^40 = y
  field_simp

theorem W_step {j : ℕ} (hj : 1 ≤ j) :
    W (2^(j+1)) - W (2^j) = log 2 ^ 40 * (1 + 39/2*log (1+(j:ℝ)⁻¹)) := by
  have hj' : 0 < (j:ℝ) := by positivity
  have hl := log_pos one_lt_two
  simp only [W,log_pow,Nat.cast_add,Nat.cast_one]
  rw [show 1+(j:ℝ)⁻¹ = (j+1:ℝ)/j by field_simp,
    log_div (by positivity) hj'.ne',log_mul (by positivity) hl.ne',log_mul hj'.ne' hl.ne']
  ring

theorem integral_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, 1 ≤ j →
      |integralMain j - (W (2^(j+1)) - W (2^j))| ≤ C*((j:ℝ)^2)⁻¹ := by
  obtain ⟨D,hD,h⟩ := binomial_log
  refine ⟨log 2^40 * D,by positivity,?_⟩
  intro j hj
  rw [integral_eq hj,W_step hj,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ log 2^40),
    mul_assoc,← inv_pow]
  exact mul_le_mul_of_nonneg_left
    (h _ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hj))) (by positivity)

end Selberg.Dyadic
