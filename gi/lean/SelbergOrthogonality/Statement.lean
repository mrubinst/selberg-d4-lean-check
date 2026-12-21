module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-!
# The Selberg class, Selberg's conjectures and the assertions of the main theorems

A Dirichlet series `F(s) = ∑ a(n) n^(-s)` is represented by its coefficients. In
`ArithmeticFunction ℂ` multiplication is Dirichlet convolution, so it is the product of
Dirichlet series, and `1` is the constant function `1`.

This file contains every definition used in the statements of the main theorems. It imports only
Mathlib.
-/

noncomputable section

open Filter Finset
open scoped ComplexConjugate

namespace Selberg

abbrev Coeff := ArithmeticFunction ℂ

/-! ## The axioms of the Selberg class -/

/-- A bound for the order of an entire function, with the constants absorbed
into a single positive real number and a natural exponent. -/
def FiniteOrder (g : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ s : ℂ, ‖g s‖ ≤ Real.exp (C * (1 + ‖s‖) ^ d)

/-- The data of a functional equation: `Q > 0`, the gamma factors `Γ(λ_j s + μ_j)` with
`λ_j > 0` and `Re μ_j ≥ 0`, and the root number `ω` with `|ω| = 1`. A list of length zero
is allowed. -/
structure Archimedean where
  Q : ℝ
  hQ : 0 < Q
  r : ℕ
  weight : Fin r → ℝ
  shift : Fin r → ℂ
  hw : ∀ j, 0 < weight j
  hs : ∀ j, 0 ≤ (shift j).re
  root : ℂ
  hr : ‖root‖ = 1

/-- The degree `2 ∑ λ_j`. -/
def Archimedean.degree (A : Archimedean) : ℝ := 2 * ∑ j, A.weight j

/-- The factor `Q^s ∏ Γ(λ_j s + μ_j)` of the completed function. -/
def Archimedean.factor (A : Archimedean) (s : ℂ) : ℂ :=
  (A.Q : ℂ) ^ s * ∏ j, Complex.Gamma (A.weight j * s + A.shift j)

/-- The regularized continuation is `g(s) = (s - 1)^m F(s)`. It is entire of finite order, the
series converges absolutely to `F(s)` for `Re s > 1`, and `Λ(s) = ω conj(Λ(1 - conj s))`, where
`Λ(s) = Q^s ∏ Γ(λ_j s + μ_j) F(s)`. The functional equation is imposed on the open strip
`0 < Re s < 1`, where all gamma factors are regular. This is equivalent to its meromorphic
version by analytic continuation. For `m = 0` the function `g` is the entire continuation of `F`
itself. -/
structure Continuation (a : Coeff) (A : Archimedean) (m : ℕ) (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  order : FiniteOrder g
  series : ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (g s / (s - 1) ^ m)
  equation : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    A.factor s * (g s / (s - 1) ^ m) =
      A.root * conj (A.factor (1 - conj s) *
        (g (1 - conj s) / ((1 - conj s) - 1) ^ m))

/-- The Ramanujan bound `a(n) ≪ n^ε` for every `ε > 0`. -/
def Ramanujan (a : Coeff) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ ε

/-- The term `b(p^j) p^(-js)` of the logarithm. Index `i.2 = 0` represents the first power of
the prime `i.1`. -/
def logTerm (b : ℕ → ℕ → ℂ) (s : ℂ) (i : Nat.Primes × ℕ) :=
  b i.1.val (i.2+1) * ((i.1.val:ℂ)^(-s))^(i.2+1)

/-- The Euler product: `log F(s) = ∑_p ∑_j b(p^j) p^(-js)` for `Re s > 1`, with
`b(p^j) ≪ p^(jθ)` for some `θ < 1/2`. Here `b p j` stands for `b(p^j)`. -/
def GlobalEuler (a : Coeff) : Prop :=
  ∃ (θ C : ℝ) (b : ℕ → ℕ → ℂ), θ < 1/2 ∧ 0 < C ∧
    (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → ‖b p j‖ ≤ C * (p:ℝ)^((j:ℝ)*θ)) ∧
    ∀ s : ℂ, 1 < s.re → Summable (logTerm b s) ∧
      LSeries a s = Complex.exp (∑' i, logTerm b s i)

/-- The Selberg class. Absolute convergence for `Re s > 1` is included in `Continuation`. -/
def SelbergClass (a : Coeff) : Prop :=
  a 1 = 1 ∧ Ramanujan a ∧ GlobalEuler a ∧
    ∃ (A : Archimedean) (m : ℕ) (g : ℂ → ℂ), Continuation a A m g

/-- A function of the Selberg class is primitive if it is not `1` and has no factorization in the
class into two functions different from `1`. -/
def PrimitiveFunction (a : Coeff) : Prop :=
  SelbergClass a ∧ a ≠ 1 ∧ ∀ b c, SelbergClass b → SelbergClass c →
    a = b*c → b = 1 ∨ c = 1

/-! ## The prime coefficient sums and Selberg's conjectures -/

/-- The primes `p ≤ x`. -/
def primesTo (x : ℝ) : Finset ℕ := (Icc 1 ⌊x⌋₊).filter Nat.Prime

/-- The sum of `a(p) conj(b(p)) / p` over the primes `p ≤ x`. -/
def corr (a b : Coeff) (x : ℝ) : ℂ :=
  ∑ p ∈ primesTo x, a p * conj (b p) / (p : ℂ)

/-- The sum of `|a(p)|^2 / p` over the primes `p ≤ x`. -/
def diag (a : Coeff) (x : ℝ) : ℝ :=
  ∑ p ∈ primesTo x, ‖a p‖ ^ 2 / (p : ℝ)

/-- `∑_{p ≤ x} |a(p)|^2 / p = n log log x + O(1)`. -/
def DiagonalLaw (a : Coeff) (n : ℤ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, |diag a x - n * Real.log (Real.log x)| ≤ C

/-- `∑_{p ≤ x} a(p) conj(b(p)) / p = O(1)`. -/
def MixedLaw (a b : Coeff) : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ‖corr a b x‖ ≤ C

/-- The first part of Conjecture 1.1: for every `F` in the Selberg class there is an integer
`n_F` such that the diagonal sum is `n_F log log x + O(1)`. This is (11) in Selberg's lecture. -/
def DiagonalConjecture : Prop :=
  ∀ a : Coeff, SelbergClass a → ∃ n : ℤ, DiagonalLaw a n

/-- The second part of Conjecture 1.1: `n_F = 1` for every primitive `F`. This is (12) in
Selberg's lecture. -/
def PrimitiveDiagonalConjecture : Prop :=
  ∀ a : Coeff, PrimitiveFunction a → DiagonalLaw a 1

/-- Conjecture 1.2: the mixed sum of two distinct primitive functions is bounded. This is (13) in
Selberg's lecture. -/
def MixedConjecture : Prop :=
  ∀ a b : Coeff, PrimitiveFunction a → PrimitiveFunction b → a ≠ b → MixedLaw a b

/-! ## The assertions of the main theorems -/

/-- `W(x) = (log 2)^39 log x + (39/2) (log 2)^40 log log x`. -/
def W (x : ℝ) := Real.log 2^39 * Real.log x + 39/2 * Real.log 2^40 * Real.log (Real.log x)

/-- For `Re s ≥ r` the series and the Euler product `∏ (1 + a(p) p^(-s))` converge absolutely to
`F(s)`. -/
def AbsoluteProduct (a : Coeff) (F : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ s : ℂ, r ≤ s.re → LSeriesHasSum a s (F s) ∧
    Summable (fun p : Nat.Primes => ‖a p‖ / (p.val:ℝ)^s.re) ∧
    HasProd (fun p : Nat.Primes => 1 + a p * (p.val:ℂ)^(-s)) (F s)

/-- The assertions of Theorem 1.3 about `F_+ = F 1` and `F_- = F (-1)`: both functions lie in the
Selberg class and have real coefficients, they are entire of degree `101` with the same functional
equation, their Euler products `∏ (1 + a(p) p^(-s))` converge absolutely for `Re s ≥ 1`, and the
sum for `F_ε` and `F_δ` is `ε δ W(x) + O(1)`. -/
structure LargeSums (F : ℤˣ → Coeff) : Prop where
  mem : ∀ ε, SelbergClass (F ε)
  real : ∀ ε n, (F ε n).im = 0
  entire : ∃ (A : Archimedean) (g : ℤˣ → ℂ → ℂ), A.degree = 101 ∧
    ∀ ε, Continuation (F ε) A 0 (g ε) ∧ AbsoluteProduct (F ε) (g ε) 1
  sums : ∀ ε δ : ℤˣ, ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
    ‖corr (F ε) (F δ) x - ((ε * δ : ℤˣ) : ℤ) * (W x : ℂ)‖ ≤ C

/-- The assertions of Theorem A.1: an entire function of degree `25` in the Selberg class with
`F(s) = ∏ (1 + c_p p^(-s))` for `Re s ≥ 3/5`, where `c_p = a(p)` is real, `|c_p| ≤ 1` and
`∑ |c_p| / p^(3/5) ≤ 1/8`. Its abscissa of absolute convergence is at most `3/5`, all its
coefficients are bounded by `1` and its diagonal sum is bounded by `1/8`. -/
structure SmallAbscissa (a : Coeff) : Prop where
  mem : SelbergClass a
  entire : ∃ (A : Archimedean) (g : ℂ → ℂ), A.degree = 25 ∧
    Continuation a A 0 g ∧ AbsoluteProduct a g (3/5)
  real : ∀ n, (a n).im = 0
  bound : ∀ n, ‖a n‖ ≤ 1
  summable : Summable fun p : Nat.Primes => ‖a p‖ / (p.val:ℝ)^(3/5:ℝ)
  prime_sum : ∑' p : Nat.Primes, ‖a p‖ / (p.val:ℝ)^(3/5:ℝ) ≤ 1/8
  abscissa : LSeries.abscissaOfAbsConv a ≤ ((3/5:ℝ) : EReal)
  diagonal : ∀ x : ℝ, diag a x ≤ 1/8

end Selberg
