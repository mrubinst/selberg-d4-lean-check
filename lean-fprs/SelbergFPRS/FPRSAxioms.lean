import Mathlib

/-!
# The axioms of Farmer, Pitale, Ryan and Schmidt

The five axioms for a *tempered balanced analytic `L`-function* of
D. W. Farmer, A. Pitale, N. C. Ryan and R. Schmidt, *Analytic L-functions: definitions, theorems,
and connections*, Bull. AMS 56 (2019), §2 (arXiv 1711.10375, `defns-submitted.tex`, lines 355–560).
Each field below quotes the axiom it formalizes. This file imports only Mathlib.

Conventions.
* `Γ_ℝ(s) = π^{-s/2} Γ(s/2)` and `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)`, the standard normalizations.
* The `L`-function is given by its coefficients `a` (Dirichlet series `∑ a(n) n^{-s}`) and a function
  `L : ℂ → ℂ`, its continuation; `L` is required to agree with the series for `Re s > 1`.
* The local polynomials are `F p`, a polynomial for every natural `p` (only primes matter).
* The finite set `S` contains the poles of `L` (Axiom 1b). The completed function is represented
  by a function `Λ` that equals `N^{s/2} ∏ Γ_ℝ(s + μ_j) ∏ Γ_ℂ(s + ν_k) L(s)` wherever all gamma
  factors are regular and `s ∉ S`, and is holomorphic off `S ∪ (1 - conj S)`. (Mathlib's `Gamma`
  takes the value `0` at its poles, so the product formula is not used there.)
* Axiom 2a is read as boundedness in vertical strips *away from the poles of `Λ`*, i.e. at distance
  `≥ δ` from `S ∪ (1 - conj S)` for each `δ > 0`; see the proof of Corollary 1.6 of the paper for why
  the literal reading ("away from the poles of the `L`-function") would exclude every `L`-function
  with a pole.
-/

noncomputable section
open Complex
open scoped ComplexConjugate

namespace FPRS

/-- `Γ_ℝ(s) = π^{-s/2} Γ(s/2)`. -/
def GammaR (s : ℂ) : ℂ := (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)

/-- `Γ_ℂ(s) = 2 (2π)^{-s} Γ(s)`. -/
def GammaC (s : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s

/-- The data of Axioms 2–5: the conductor `N`, the signature `(d₁, d₂)`, the spectral parameters
`μ_j`, `ν_k`, the sign `ε`, the central character `χ` modulo `N`, and the local polynomials `F_p`. -/
structure Data where
  N : ℕ
  hN : 0 < N
  d₁ : ℕ
  d₂ : ℕ
  μ : Fin d₁ → ℂ
  ν : Fin d₂ → ℂ
  ε : ℂ
  χ : DirichletCharacter ℂ N
  F : ℕ → Polynomial ℂ

/-- The degree `d = d₁ + 2 d₂`. -/
def Data.d (D : Data) : ℕ := D.d₁ + 2 * D.d₂

/-- `N^{s/2} ∏ Γ_ℝ(s + μ_j) ∏ Γ_ℂ(s + ν_k)`, the factor in (Ax2.1). -/
def Data.gammaFactor (D : Data) (s : ℂ) : ℂ :=
  (D.N : ℂ) ^ (s / 2) * (∏ j, GammaR (s + D.μ j)) * ∏ k, GammaC (s + D.ν k)

/-- All gamma factors of (Ax2.1) are regular at `s`: `s + μ_j ∉ -2ℕ` and `s + ν_k ∉ -ℕ`. -/
def Data.Regular (D : Data) (s : ℂ) : Prop :=
  (∀ j, ∀ n : ℕ, s + D.μ j ≠ -(2 * n : ℂ)) ∧ (∀ k, ∀ n : ℕ, s + D.ν k ≠ -(n : ℂ))

/-- The reflected set `1 - conj S`. -/
def refl (S : Finset ℂ) : Set ℂ := (fun ρ => 1 - conj ρ) '' (S : Set ℂ)

/-- **Axiom 1 (Analytic properties).** `L(s) = ∑ a_n n^{-s}`.
(a) *Convergence:* `L(s)` converges absolutely for `σ > 1`.
(b) *Analytic continuation:* `L(s)` continues to a meromorphic function having only finitely many
poles, with all poles lying on the `σ = 1` line. -/
def Axiom1 (a : ArithmeticFunction ℂ) (L : ℂ → ℂ) (S : Finset ℂ) : Prop :=
  (∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ L s = LSeries a s) ∧
  (∀ ρ ∈ S, ρ.re = 1) ∧ DifferentiableOn ℂ L (↑S)ᶜ ∧ (∀ ρ ∈ S, MeromorphicAt L ρ)

/-- **Axiom 2 (Functional equation).** `N > 0`, `d = d₁ + 2 d₂`, and the completed `L`-function
`Λ(s) = N^{s/2} ∏ Γ_ℝ(s + μ_j) ∏ Γ_ℂ(s + ν_k) L(s)` (Ax2.1) has the properties
(a) *bounded in vertical strips* (away from the poles), and
(b) *functional equation:* there is `ε ∈ ℂ` with `Λ(s) = ε conj(Λ(1 - conj s))` (Ax2.2). -/
def Axiom2 (D : Data) (L : ℂ → ℂ) (S : Finset ℂ) (Λ : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, D.Regular s → s ∉ S → Λ s = D.gammaFactor s * L s) ∧
  DifferentiableOn ℂ Λ ((↑S)ᶜ ∩ (refl S)ᶜ) ∧
  (∀ σ₁ σ₂ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      (∀ ρ ∈ (↑S ∪ refl S : Set ℂ), δ ≤ ‖s - ρ‖) → ‖Λ s‖ ≤ C) ∧
  (∀ s : ℂ, s ∉ (↑S ∪ refl S : Set ℂ) → Λ s = D.ε * conj (Λ (1 - conj s)))

/-- **Axiom 3 (Euler product).** `L(s) = ∏_p F_p(p^{-s})^{-1}` (Ax3.1), absolutely convergent for
`σ > 1`. (a) *Polynomial:* `F_p` is a polynomial with `F_p(0) = 1`.
(b) *Degree:* if `p ∤ N` then `deg F_p = d`, and if `p ∣ N` then `deg F_p < d`. -/
def Axiom3 (D : Data) (L : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 1 < s.re →
    HasProd (fun p : Nat.Primes => ((D.F p).eval ((p : ℂ) ^ (-s)))⁻¹) (L s) ∧
    Summable (fun p : Nat.Primes => ‖((D.F p).eval ((p : ℂ) ^ (-s)))⁻¹ - 1‖)) ∧
  (∀ p : ℕ, p.Prime → (D.F p).coeff 0 = 1) ∧
  (∀ p : ℕ, p.Prime → (¬ p ∣ D.N → (D.F p).natDegree = D.d) ∧ (p ∣ D.N → (D.F p).natDegree < D.d))

/-- **Axiom 4 (Temperedness).** (a) *Selberg bound:* `Re μ_j ∈ {0, 1}` and
`Re ν_k ∈ {1/2, 1, 3/2, 2, …}`. (b) *Ramanujan bound:* `F_p(z) = (1 - α_{1,p} z) ⋯ (1 - α_{d_p,p} z)`
with `α_{j,p} ≠ 0`; if `p ∤ N` then `|α_{j,p}| = 1`; if `p ∣ N` then `|α_{j,p}| = p^{-m_j/2}` with
`m_j ∈ {0, 1, 2, …}` and `∑ m_j ≤ d - d_p`. -/
def Axiom4 (D : Data) : Prop :=
  (∀ j, (D.μ j).re = 0 ∨ (D.μ j).re = 1) ∧
  (∀ k, ∃ m : ℕ, 1 ≤ m ∧ (D.ν k).re = (m : ℝ) / 2) ∧
  (∀ p : ℕ, p.Prime → ∃ α : Multiset ℂ,
    D.F p = (α.map fun z => 1 - Polynomial.C z * Polynomial.X).prod ∧ (∀ z ∈ α, z ≠ 0) ∧
    (¬ p ∣ D.N → ∀ z ∈ α, ‖z‖ = 1) ∧
    (p ∣ D.N → ∃ m : Multiset ℕ, α.map (fun z => ‖z‖) = m.map (fun k => (p : ℝ) ^ (-(k : ℝ) / 2)) ∧
      m.sum + (D.F p).natDegree ≤ D.d))

/-- **Axiom 5 (Central character).** There is a Dirichlet character `χ` mod `N`.
(a) *Highest degree term:* for every prime `p`, `F_p(z) = 1 - a_p z + ⋯ + (-1)^d χ(p) z^d` (Ax5.1).
(b) *Balanced:* `Im(∑ μ_j + ∑ (2ν_k + 1)) = 0`.
(c) *Parity:* `χ(-1) = (-1)^{∑ μ_j + ∑ (2ν_k + 1)}` (Ax5.2). -/
def Axiom5 (D : Data) (a : ArithmeticFunction ℂ) : Prop :=
  (∀ p : ℕ, p.Prime → (D.F p).coeff 1 = -a p ∧ (D.F p).natDegree ≤ D.d ∧
      (D.F p).coeff D.d = (-1) ^ D.d * D.χ (p : ZMod D.N)) ∧
  ((∑ j, D.μ j) + ∑ k, (2 * D.ν k + 1)).im = 0 ∧
  ∃ m : ℤ, (∑ j, D.μ j) + (∑ k, (2 * D.ν k + 1)) = m ∧ D.χ (-1) = (-1) ^ m

/-- Axioms 1–5 with a given finite set `S` of poles of `L`. -/
def SatisfiesWith (a : ArithmeticFunction ℂ) (L : ℂ → ℂ) (D : Data) (S : Finset ℂ) : Prop :=
  ∃ Λ : ℂ → ℂ, Axiom1 a L S ∧ Axiom2 D L S Λ ∧ Axiom3 D L ∧ Axiom4 D ∧ Axiom5 D a

/-- `L` (with coefficients `a`) is a tempered balanced analytic `L`-function with data `D`:
there are a finite set `S` of poles and a completed function `Λ` satisfying Axioms 1–5. -/
def Satisfies (a : ArithmeticFunction ℂ) (L : ℂ → ℂ) (D : Data) : Prop :=
  ∃ S : Finset ℂ, SatisfiesWith a L D S

end FPRS
