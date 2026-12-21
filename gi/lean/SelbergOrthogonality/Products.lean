module

public import SelbergOrthogonality.DivisorBound
public import SelbergOrthogonality.PairTheorems
public import SelbergOrthogonality.Scale

@[expose] public section

/-! # Products in the Selberg class and complementary factors -/

noncomputable section
open Real Filter Finset
open scoped ComplexConjugate
namespace Selberg

def Archimedean.join (A B : Archimedean) : Archimedean where
  Q := A.Q * B.Q
  hQ := mul_pos A.hQ B.hQ
  r := A.r + B.r
  weight := Fin.append A.weight B.weight
  shift := Fin.append A.shift B.shift
  hw := by
    intro i
    refine Fin.addCases (motive := fun i => 0 < Fin.append A.weight B.weight i) ?_ ?_ i
    · intro j; simpa using A.hw j
    · intro j; simpa using B.hw j
  hs := by
    intro i
    refine Fin.addCases (motive := fun i => 0 ≤ (Fin.append A.shift B.shift i).re) ?_ ?_ i
    · intro j; simpa using A.hs j
    · intro j; simpa using B.hs j
  root := A.root * B.root
  hr := by rw [norm_mul,A.hr,B.hr,one_mul]

theorem Archimedean.join_factor (A B : Archimedean) (s : ℂ) :
    (A.join B).factor s = A.factor s * B.factor s := by
  change (↑(A.Q*B.Q):ℂ)^s * (∏ i : Fin (A.r + B.r),
    Complex.Gamma (Fin.append A.weight B.weight i * s + Fin.append A.shift B.shift i)) = _
  rw [Fin.prod_univ_add]
  simp only [factor,Fin.append_left,Fin.append_right,
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg A.hQ.le B.hQ.le]
  ring

theorem Continuation.mul {a b : Coeff} {A B : Archimedean} {m n : ℕ} {g h : ℂ → ℂ}
    (ha : Continuation a A m g) (hb : Continuation b B n h) :
    Continuation (a*b) (A.join B) (m+n) (fun z => g z * h z) := by
  refine ⟨ha.entire.mul hb.entire,ha.order.mul hb.order,?_,?_⟩
  · intro s hs
    rw [pow_add,← div_mul_div_comm]
    exact ArithmeticFunction.LSeriesHasSum_mul (ha.series s hs) (hb.series s hs)
  intro s h₁ h₂
  rw [Archimedean.join_factor,Archimedean.join_factor,pow_add,pow_add,← div_mul_div_comm,
    ← div_mul_div_comm,mul_mul_mul_comm (A.factor s),ha.equation s h₁ h₂,hb.equation s h₁ h₂,
    show (A.join B).root = A.root * B.root from rfl]
  simp only [map_mul]
  ring

theorem GlobalEuler.mul {a b : Coeff} (ha : GlobalEuler a) (hb : GlobalEuler b)
    (he : ∀ s : ℂ, 1 < s.re → LSeries (a*b : Coeff) s = LSeries a s * LSeries b s) :
    GlobalEuler (a*b) := by
  obtain ⟨θ,C,f,hθ,hC,hf,ha⟩ := ha
  obtain ⟨τ,D,g,hτ,hD,hg,hb⟩ := hb
  refine ⟨max θ τ,C+D,fun p j => f p j + g p j,max_lt hθ hτ,by positivity,?_,?_⟩
  · intro p hp j hj
    rw [add_mul]
    have hp' := Nat.one_le_cast (α := ℝ) |>.mpr hp.one_le
    apply (norm_add_le _ _).trans
    apply (add_le_add (hf p hp j hj) (hg p hp j hj)).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hp'
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))) hC.le)
      (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hp'
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))) hD.le)
  intro s hs
  obtain ⟨hf',ha'⟩ := ha s hs
  obtain ⟨hg',hb'⟩ := hb s hs
  rw [show logTerm (fun p j => f p j + g p j) s = fun i => logTerm f s i + logTerm g s i by
    funext i; simp only [logTerm,add_mul]]
  exact ⟨hf'.add hg',by rw [he s hs,ha',hb',hf'.tsum_add hg',Complex.exp_add]⟩

theorem SelbergClass.mul {a b : Coeff} (ha : SelbergClass a) (hb : SelbergClass b) :
    SelbergClass (a*b) := by
  obtain ⟨ha₁,ha₂,ha₃,A,m,f,hf⟩ := ha
  obtain ⟨hb₁,hb₂,hb₃,B,n,g,hg⟩ := hb
  refine ⟨by rw [ArithmeticFunction.mul_apply_one,ha₁,hb₁,one_mul],ha₂.mul hb₂,
    ha₃.mul hb₃ ?_,_,_,_,hf.mul hg⟩
  intro s hs
  rw [(hf.series s hs).LSeries_eq,(hg.series s hs).LSeries_eq]
  exact (ArithmeticFunction.LSeriesHasSum_mul (hf.series s hs) (hg.series s hs)).LSeries_eq

theorem SelbergClass.one : SelbergClass 1 := by
  let A : Archimedean := ⟨1,one_pos,0,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,1,norm_one⟩
  refine ⟨by simp,?_,?_,A,0,fun _ => 1,differentiable_const _,FiniteOrder.const _,?_,?_⟩
  · intro ε hε
    refine ⟨1,fun n => ?_⟩
    by_cases hn : n = 1
    · simp [hn]
    rw [ArithmeticFunction.one_apply_ne hn,norm_zero]
    positivity
  · refine ⟨0,1,fun _ _ => 0,by norm_num,one_pos,fun p hp j hj => by simp,?_⟩
    intro s _
    rw [show logTerm (fun _ _ => 0) s = fun _ => 0 by funext; simp [logTerm]]
    simp [(unit_series s).LSeries_eq]
  · intro s _
    simpa using unit_series s
  · intro s _ _
    simp [A,Archimedean.factor]

theorem SelbergClass.prod {ι : Type*} (s : Finset ι) {f : ι → Coeff}
    (hf : ∀ i, SelbergClass (f i)) : SelbergClass (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact SelbergClass.one
  | @insert i s hi ih => rw [prod_insert hi]; exact (hf i).mul ih

theorem Selection.Decomposition.cofactor {a : Coeff} {m : ℕ} {f : Fin m → Coeff}
    (h : Decomposition a f) (i : Fin m) :
    ∃ b, SelbergClass b ∧ f i * b = a :=
  ⟨_, SelbergClass.prod (univ.erase i) (fun j => (member_iff_selbergClass _).mp (h.1 j).1),
    (mul_prod_erase _ f (mem_univ i)).trans h.2⟩

end Selberg
