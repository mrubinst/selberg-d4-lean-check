import Mathlib
import SelbergOrthogonality.Continuation

/-!
# Parameters and shared definitions

Numbering follows `selberg-d4.tex`. Everything here is a definition (plus one interface
structure, `IsCorrection`); no theorem in this file carries mathematical content.

The large parameter is the natural number `Y`; "for large `Y`" becomes `∀ᶠ Y : ℕ in atTop`.
`B = Y²`, `P = Y^{4/5}`.
-/

noncomputable section
open Real Filter

namespace SF

/-! ## Parameters (3.1)–(3.2) -/

/-- `κ = 499/500`: the weight `n^{-κ}`. -/
def κ : ℝ := 499 / 500
/-- `θ₁ = 8/25`: the short length at ordinary points. -/
def θ₁ : ℝ := 8 / 25
/-- `θ₂ = 51/100`: the length at exceptional points. -/
def θ₂ : ℝ := 51 / 100
/-- `β = 11/20`: the real part of the planted zeros. -/
def β : ℝ := 11 / 20

/-- `P = Y^{4/5}`. -/
def Pr (Y : ℕ) : ℝ := (Y : ℝ) ^ ((4 : ℝ) / 5)

/-! ## Primes in intervals -/

/-- The primes `p` with `x < p ≤ x + h` (for `x ≥ 0`). -/
def primesIn (x h : ℝ) : Finset ℕ := (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).filter Nat.Prime

/-- `π(x + h) - π(x)`. -/
def primeCountIn (x h : ℝ) : ℕ := (primesIn x h).card

/-- The block `𝒫 = {p prime : P < p ≤ P + P^{3/5}}` of (3.2). -/
def block (Y : ℕ) : Finset ℕ := primesIn (Pr Y) (Pr Y ^ ((3 : ℝ) / 5))

/-- The prescribed coefficients (7.4): `c_p = -P^β / #𝒫` on the block, `0` elsewhere. -/
def cPlant (Y : ℕ) (p : ℕ) : ℝ :=
  if p ∈ block Y then -(Pr Y ^ β) / ((block Y).card : ℝ) else 0

/-! ## Ordinary and exceptional starting points, the replacement measure (§4) -/

/-- `x` is ordinary (4.1): both windows `(x, x+h]`, `(x+100h, x+101h]` with `h = x^{θ₁}` contain
at least `0.99 h / log x` primes. -/
def ordinary (x : ℝ) : Prop :=
  99 / 100 * x ^ θ₁ / Real.log x ≤ (primeCountIn x (x ^ θ₁) : ℝ) ∧
  99 / 100 * x ^ θ₁ / Real.log x ≤ (primeCountIn (x + 100 * x ^ θ₁) (x ^ θ₁) : ℝ)

open Classical in
/-- The exponent `θ(x)` finally used: `θ₁` at ordinary points, `θ₂` at exceptional points. -/
def thE (x : ℝ) : ℝ := if ordinary x then θ₁ else θ₂

/-- `h = x^{θ(x)}`. -/
def hl (x : ℝ) : ℝ := x ^ thE x

/-- The primes of the first window `(x, x + h]`. -/
def win1 (x : ℝ) : Finset ℕ := primesIn x (hl x)
/-- The primes of the second window `(x + 100h, x + 101h]`. -/
def win2 (x : ℝ) : Finset ℕ := primesIn (x + 100 * hl x) (hl x)

/-- The mean of a finite set of naturals (`b₁`, `b₂` of §4.2). -/
def fmean (S : Finset ℕ) : ℝ := (∑ p ∈ S, (p : ℝ)) / (S.card : ℝ)

/-- `λ = (b₁ - x) / (b₂ - b₁)` of (4.4). -/
def lam (x : ℝ) : ℝ := (fmean (win1 x) - x) / (fmean (win2 x) - fmean (win1 x))

open Classical in
/-- The weight `D_x({p})` of the replacement measure (4.4): `D_x = (1+λ) U₁ - λ U₂` for `x ≥ Y`,
and `D_x = 0` for `x < Y`. -/
def Dw (Y : ℕ) (x : ℝ) (p : ℕ) : ℝ :=
  if x < Y then 0 else
    (if p ∈ win1 x then (1 + lam x) / ((win1 x).card : ℝ) else 0) -
    (if p ∈ win2 x then lam x / ((win2 x).card : ℝ) else 0)

/-- `D_x φ = ∑_p D_x({p}) φ(p)`. Every prime with `D_x({p}) ≠ 0` is `≤ x + 101 h`. -/
def Dapp (Y : ℕ) (x : ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∑ p ∈ Finset.range (⌊x + 101 * hl x⌋₊ + 1), Dw Y x p * φ p

open Classical in
/-- The replacement `Dz` of a sequence (a discrete measure on the positive integers), at `p`:
`(Dz)({p}) = ∑_n z_n D_n({p})`. Only `n < p` can contribute. -/
def Dseq (Y : ℕ) (z : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ n ∈ Finset.range p, z n * Dw Y (n : ℝ) p

/-! ## Norms (4.7), (5.4), (5.10), (7.6) -/

/-- `∑ |z_n| n^{-κ} < ∞`. (The term `n = 0` vanishes since `0 ^ (-κ) = 0`.) -/
def WSummable (z : ℕ → ℝ) : Prop := Summable fun n : ℕ => |z n| * (n : ℝ) ^ (-κ)

/-- `‖z‖ = ∑ |z_n| n^{-κ}` (4.7); meaningful together with `WSummable z`. -/
def wnorm (z : ℕ → ℝ) : ℝ := ∑' n : ℕ, |z n| * (n : ℝ) ^ (-κ)

/-- An input (§6): `‖z‖_in < ∞`. -/
def InBounded (z : ℕ → ℝ) : Prop :=
  WSummable z ∧ BddAbove (Set.range fun n : ℕ => |z n| * (n : ℝ) ^ (-(1 / 500 : ℝ)))

/-- `‖z‖_in = ‖z‖ + sup_n |z_n| n^{-0.002}` (5.10). -/
def innorm (z : ℕ → ℝ) : ℝ :=
  wnorm z + ⨆ n : ℕ, |z n| * (n : ℝ) ^ (-(1 / 500 : ℝ))

/-- `‖c‖_pr = max(sup |c_p|, ∑ |c_p| p^{-κ})` (7.6), for sequences supported on primes `> Y`. -/
def prnorm (c : ℕ → ℝ) : ℝ := max (⨆ n : ℕ, |c n|) (wnorm c)

/-- A trial sequence in the box `𝔅` of (7.6): supported on primes `p > Y`, with `‖c‖_pr ≤ δ`. -/
def Admissible (Y : ℕ) (δ : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ n, c n ≠ 0 → n.Prime ∧ Y < n) ∧ WSummable c ∧ (∀ n, |c n| ≤ δ) ∧ wnorm c ≤ δ

/-- A density `f` on `(0, ∞)` of finite norm (5.4) (pointwise version of the sup). -/
def DensOK (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ MeasureTheory.IntegrableOn (fun y => y ^ (-κ) * |f y|) (Set.Ioi 0) ∧
    BddAbove ((fun y => y ^ (1 - κ) * |f y|) '' Set.Ioi 0)

/-- `‖f‖_* = ∫ y^{-κ} |f(y)| dy + sup_{y>0} y^{1-κ} |f(y)|` (5.4). -/
def dnorm (f : ℝ → ℝ) : ℝ :=
  (∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |f y|) + sSup ((fun y => y ^ (1 - κ) * |f y|) '' Set.Ioi 0)

/-! ## The Euler product (§7) -/

/-- The sign `η(p) = χ₋₄(p)` of the local polynomial at `p`, as a real number: `0` at even `n`,
`1` for `n ≡ 1`, `-1` for `n ≡ 3 (mod 4)` (Mathlib's `ZMod.χ₄`). -/
def eta (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

/-- Coefficients `A_k(η, t)` of `1 / Q_{t,η}(X)`, `Q_{t,η}(X) = 1 - tX - ηtX^3 + ηX^4` (13.1):
`A_{k+1} = t A_k + η t A_{k-2} - η A_{k-3}`, `A_0 = 1`. For `η = -1` this is `1/P_t` of (1.5). -/
def localCoeff (e t : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => t * localCoeff e t k + (if 2 ≤ k then e * t * localCoeff e t (k - 2) else 0)
      - (if 3 ≤ k then e * localCoeff e t (k - 3) else 0)
termination_by k => k
decreasing_by all_goals omega

/-- The Euler product `∏_p Q_{c_p,χ(p)}(p^{-s})^{-1}` as a coefficient sequence: multiplicative, with
`a(p^k) = A_k(χ(p), c_p)`. -/
def eulerCoeff (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else n.factorization.prod fun p k => localCoeff (eta p) (c p) k

/-- All prime coefficients: the prescribed ones (7.4) plus the variable ones `c` (above `Y`). -/
def cTot (Y : ℕ) (c : ℕ → ℝ) (p : ℕ) : ℝ := cPlant Y p + c p

/-- The input (7.7): `z(c) = a(c) - ∑_{p > Y} c_p δ_p`. -/
def zIn (Y : ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ := eulerCoeff (cTot Y c) n - c n

/-! ## The theta function and the continuation -/

/-- `G_t(u) = exp(-π t √(u/B))` with `B = Y²`. -/
def Gt (Y : ℕ) (t u : ℝ) : ℝ := Real.exp (-(π / Y) * t * Real.sqrt u)

/-- `Θ(t) = ∑ a(n) exp(-π t √(n/B))` (9.1). -/
def thetaSum (Y : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, a n * Gt Y t n

/-- `H(t) = ∫ (G_t(x) - D_x G_t) dμ(x)` of (6.3), for `μ = z - f` (atoms `z`, density `f`). -/
def Hfun (Y : ℕ) (z : ℕ → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑' n : ℕ, z n * (Gt Y t n - Dapp Y n (fun p => Gt Y t p))) -
    ∫ x in Set.Ioi (0 : ℝ), f x * (Gt Y t x - Dapp Y x (fun p => Gt Y t p))

/-- A real sequence as an arithmetic function over `ℂ` (the value at `0` is forced to be `0`). -/
def toCoeff (a : ℕ → ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else (a n : ℂ), by simp⟩

/-- `q = π / Y`, so that `q √n = π √(n/B)`; Gu–Iskander's `theta a 2 q` is our `Θ`. -/
def qY (Y : ℕ) : ℝ := π / Y

theorem qY_pos {Y : ℕ} (hY : 0 < Y) : 0 < qY Y :=
  div_pos pi_pos (Nat.cast_pos.mpr hY)

/-- The gamma data `Q^s Γ(2s)` with `Q = q^{-2} = B/π²` (9.6): degree `4`. -/
def archY {Y : ℕ} (hY : 0 < Y) : Selberg.Archimedean :=
  Selberg.arch (by norm_num : (0 : ℝ) < 2) (qY_pos hY)

/-- The entire function `F`: Gu–Iskander's continuation `Λ(s) / (Q^s Γ(2s))`, where `Λ(s)` is the
Mellin transform (9.5) of `Θ`. -/
def gY (Y : ℕ) (a : ℕ → ℝ) : ℂ → ℂ := Selberg.continuation (toCoeff a) 2 (qY Y)

/-! ## The Fourier transform of a sphere in `ℝ⁴` (§2.2, §5) -/

/-- `J(v) = 2 J₁(v) / v = ∑_j (-1)^j (v/2)^{2j} / (j! (j+1)!)` (2.5). -/
def Jb (v : ℝ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j * (v / 2) ^ (2 * j) / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ))

/-- The kernel `L_x(y) = (V₄/B) (J_y(x) - D_x J_y)` of (5.2), with `V₄ = π²/2`, `B = Y²` and
`J_y(u) = J(2π (u y / B²)^{1/4}) = J(2π (u y)^{1/4} / Y)`. Set to `0` for `x ≤ 0`. -/
def Lx (Y : ℕ) (x y : ℝ) : ℝ :=
  if x ≤ 0 then 0 else
    (π ^ 2 / 2) / (Y : ℝ) ^ 2 *
      (Jb (2 * π * (x * y) ^ ((1 : ℝ) / 4) / Y) -
        Dapp Y x (fun p => Jb (2 * π * ((p : ℝ) * y) ^ ((1 : ℝ) / 4) / Y)))

/-- `‖L_x‖_*` (5.4). -/
def Lstar (Y : ℕ) (x : ℝ) : ℝ :=
  (∫ y in Set.Ioi (0 : ℝ), y ^ (-κ) * |Lx Y x y|) +
    ⨆ y : Set.Ioi (0 : ℝ), (y : ℝ) ^ (1 - κ) * |Lx Y x y|

/-! ## The interface of the correcting operator `T` (§6) -/

/-- The properties of the linear map `T` of (6.2) used downstream, with an absolute constant `C`.
`Tz = -Dz + Df` with `f = Kz - K²z + ⋯`; `ρ = Tz + Dz = Df` is the small part. -/
structure IsCorrection (Y : ℕ) (C : ℝ) (T : (ℕ → ℝ) → (ℕ → ℝ)) : Prop where
  /-- `Tz` lives on the primes `p > Y`. -/
  supp : ∀ z n, T z n ≠ 0 → n.Prime ∧ Y < n
  /-- Preservation of differences of bounded inputs (additivity on inputs). -/
  sub : ∀ z z', InBounded z → InBounded z' → ∀ n, T (fun m => z m - z' m) n = T z n - T z' n
  /-- (8.14) with (6.1): `‖Df‖` and `|Df(p)|` are `≤ C Y^{-0.996} ‖z‖_in`. -/
  rem : ∀ z, InBounded z → WSummable (fun n => T z n + Dseq Y z n) ∧
    wnorm (fun n => T z n + Dseq Y z n) ≤ C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z ∧
    ∀ n, |T z n + Dseq Y z n| ≤ C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z
  /-- (6.1)–(6.3): the density `f`, the formula `Tz = -Dz + Df`, and the decomposition of the
  theta function `Θ(t) = H(t) + t^{-2} H(1/t)` of Lemma 6.1, for inputs with `z_0 = 0`. -/
  dens : ∀ z, InBounded z → z 0 = 0 → ∃ f : ℝ → ℝ, DensOK f ∧
    dnorm f ≤ C * (Y : ℝ) ^ (-(249 / 250 : ℝ)) * innorm z ∧
    (∀ n, T z n = -Dseq Y z n + ∫ x in Set.Ioi (0 : ℝ), f x * Dw Y x n) ∧
    ∀ t : ℝ, 0 < t → thetaSum Y (fun n => z n + T z n) t = Hfun Y z f t + t ^ (-(2 : ℝ)) * Hfun Y z f (1 / t)
  /-- Lemma 6.1: the theta relation for `z + Tz`. -/
  theta : ∀ z, InBounded z → z 0 = 0 → ∀ t : ℝ, 0 < t →
    thetaSum Y (fun n => z n + T z n) t = t ^ (-(2 : ℝ)) * thetaSum Y (fun n => z n + T z n) (1 / t)

end SF
