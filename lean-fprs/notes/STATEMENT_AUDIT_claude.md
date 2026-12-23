# Statement audit (Claude, 22 Dec 2026): `FPRSAxioms.lean`, `Statement.lean`, `Inputs.lean`

Read-only audit. I built nothing, so elaboration was not checked. Every claim about Mathlib
semantics below comes from my knowledge of Mathlib, because there is no Mathlib checkout on the
laptop. The sources compared were:

* FPRS `defns-submitted.tex`, lines 355–560 (the axioms), §2.1.1 "Comments on the terminology"
  (the `axioms_comments` label, with the Schwarz reflection `\overline f(z)=\overline{f(\bar z)}` at l. 589),
  and Theorem `thm:niceness`.
* `selberg-d4.tex`: the paragraph before Theorem 1.5, Theorem 1.5, the proof of Corollary 1.6,
  and §13.
* Gu–Iskander `Statement.lean` in `refs/gu_iskander_lean_20261220/repo`. The HEAD of that repo is
  `21907d93…`, which is exactly `GICOMMIT` in `check/chk.sh`, and the working tree is clean.

**Verdict.** I found no error that changes what the statement means. `FPRS.Satisfies` matches the
five FPRS axioms, using the paper's reading of 2a. `SF.MainStatement` says Theorem 1.5 (i)–(iii),
restricted as intended. There is one real problem, in the check pipeline (finding 1). Finding 2 is
a formal weakening, and I recommend fixing it. The other findings are cosmetic.

---

## Findings

### 1. `check/mkchallenge.py` does not freeze `FPRSAxioms.lean` (severity: **wrong**, in the verification pipeline rather than the statement)

`Statement.lean` imports `SelbergFPRS.FPRSAxioms`. `mkchallenge.py` copies only `Inputs.lean`
(to `SFChallengeInputs`). It rewrites only `import SelbergFPRS.Inputs`, so the challenge
`SFChallenge.lean` would import `SelbergFPRS.FPRSAxioms` **from the solution library**.

The consequence: if `FPRSAxioms.lean` were weakened on the solution side, the comparator would
not notice. The challenge would pick up the weakened `FPRS.Satisfies`, and the two statements
would still agree. Half of the trusted statement would then go unchecked. The script's own comment
gives a second reason to mirror the module: auxiliary numeral constants are named per module.

There are also stale leftovers:
* `check/SD4Challenge.lean` and `check/SD4ChallengeInputs.lean` are the old statement (Theorem 1.2,
  with `DiagonalLaw`, and without FPRS). They should be deleted or regenerated.
* `mkchallenge.py` says `<lean_d4 dir>` in its usage line.

Replacement for the body of `mkchallenge.py`:

```python
import sys, pathlib
d = pathlib.Path(sys.argv[1])
inp = (d / 'SelbergFPRS/Inputs.lean').read_text()
ax  = (d / 'SelbergFPRS/FPRSAxioms.lean').read_text()
st  = (d / 'SelbergFPRS/Statement.lean').read_text()
assert st.count('import SelbergFPRS.Inputs') == 1 and st.count('import SelbergFPRS.FPRSAxioms') == 1
assert st.count('end SF') == 1 and 'import SelbergFPRS' not in ax
st = st.replace('import SelbergFPRS.Inputs', 'import SFChallengeInputs')
st = st.replace('import SelbergFPRS.FPRSAxioms', 'import SFChallengeFPRS')
assert 'import SelbergFPRS' not in st
st = st.replace('end SF', '/-- To be proved. -/\ntheorem main : MainStatement := by\n  sorry\n\nend SF')
(d / 'check' / 'SFChallengeInputs.lean').write_text(inp)
(d / 'check' / 'SFChallengeFPRS.lean').write_text(ax)
(d / 'check' / 'SFChallenge.lean').write_text(st)
print('wrote SFChallengeInputs.lean, SFChallengeFPRS.lean, SFChallenge.lean')
```

`chk.sh` needs matching changes:

```bash
cp $C/cmp/proj/check/SFChallenge.lean $C/cmp/proj/check/SFChallengeInputs.lean \
   $C/cmp/proj/check/SFChallengeFPRS.lean $C/cmp/proj/check/comparator.json $C/cmp/proj/
printf '\n[[lean_lib]]\nname = "SFChallenge"\nglobs = ["SFChallenge", "SFChallengeInputs", "SFChallengeFPRS"]\n' >> $C/cmp/proj/lakefile.toml
```

The mirroring works only if `FPRSAxioms.lean` keeps importing nothing but Mathlib. That is true now,
and the `assert` above enforces it.

### 2. The pole set `S` is existential, so "Λ_χ entire" in Theorem 1.5 (i) is not stated (severity: **too weak**, formally only; mathematically equivalent)

`FPRS.Satisfies a g D` is `∃ S Λ, …`. Here `g` is entire, by `Continuation a A 0 g`. A prover may
still choose `S = {1}`. Then 2a, 2b and the holomorphy of Λ are required only off `{0, 1}`. In
particular the prover would not have to show the cancellation `g(0) = 0` against the pole of
`Γ_ℝ(s)` at `0`.

This buys nothing mathematically. The gamma factors are regular on `Re s = 1`, and `g` is entire,
so Λ is bounded near `1`. By 2b, Λ is then bounded near `0`. So any witness with `S ≠ ∅` gives one
with `S = ∅`. But Theorem 1.5 (i) asserts an entire Λ_χ with `Λ_χ(s) = Λ_χ(1 - s)` everywhere, and the
statement should say that directly. The cost is small: the proof has to produce an entire Λ in any
case, because it must handle the poles of `Γ(2s)` at `-1/2, -1, …`.

Replacement in `FPRSAxioms.lean`, which leaves the existing meaning of `Satisfies` unchanged:

```lean
/-- Axioms 1–5 with a given finite set `S` of poles. -/
def SatisfiesWith (a : ArithmeticFunction ℂ) (L : ℂ → ℂ) (D : Data) (S : Finset ℂ) : Prop :=
  ∃ Λ : ℂ → ℂ, Axiom1 a L S ∧ Axiom2 D L S Λ ∧ Axiom3 D L ∧ Axiom4 D ∧ Axiom5 D a

/-- `L` (with coefficients `a`) is a tempered balanced analytic `L`-function with data `D`:
there are a finite set `S` of poles and a completed function `Λ` satisfying Axioms 1–5. -/
def Satisfies (a : ArithmeticFunction ℂ) (L : ℂ → ℂ) (D : Data) : Prop :=
  ∃ S : Finset ℂ, SatisfiesWith a L D S
```

In `Statement.lean`, use `FPRS.SatisfiesWith a g { … } ∅` (see finding 3 for the full text). With
`S = ∅` we have `refl ∅ = ∅`, so Axiom 2 says: Λ is entire, bounded in every vertical strip, and
satisfies `Λ s = conj (Λ (1 - conj s))` for all `s`. That is exactly (i) and (ii). `Satisfies`
follows from it by `⟨∅, h⟩`.

### 3. `F` is a free existential that is pinned only by a uniqueness argument (severity: **cosmetic**)

The local-polynomial field `F` is existentially quantified, and nothing in the statement links it
syntactically to `Q_{t,χ(p)}`. It is determined mathematically, by this chain:
* Axiom 3 gives `∏ F_p(p^{-s})^{-1} = g(s) = LSeries a s` for `σ > 1`.
* Axiom 4 gives `|α| ≤ 1`, so the product expands as an absolutely convergent Dirichlet series with
  multiplicative coefficients.
* Uniqueness of Dirichlet series, and the `HasSum` clause, then give `1/F_p = 1/Q_p` as power
  series, so `F_p = Q_p`.

So it is not a loophole. But a reader has to run that argument to see it. Making `F` explicit
removes the argument and makes the Euler-factor clause and Axiom 3 refer to the same object. It
also simplifies the proof of Axioms 3 to 5. Recommended replacement, which includes finding 2:

```lean
/-- `Q_{t,η}(X) = 1 - tX - ηtX^3 + ηX^4`. -/
def Qpoly (t η : ℂ) : Polynomial ℂ :=
  1 - Polynomial.C t * Polynomial.X - Polynomial.C (η * t) * Polynomial.X ^ 3
    + Polynomial.C η * Polynomial.X ^ 4

def MainStatement : Prop :=
  ClassicalInputs →
  ∃ (a : Selberg.Coeff) (A : Selberg.Archimedean) (g : ℂ → ℂ) (c : ℕ → ℝ) (k : ℕ)
    (χ : DirichletCharacter ℂ (2 ^ (4 * k + 8))),
    Selberg.SelbergClass a ∧ A.degree = 4 ∧ Selberg.Continuation a A 0 g ∧
    (∀ n, (a n).im = 0) ∧ c 2 = 0 ∧
    (∀ p : ℕ, p.Prime → |c p| ≤ 1 / 4 ∧ ∀ x : ℂ, ‖x‖ < 1 →
      HasSum (fun j : ℕ => a (p ^ j) * x ^ j)
        ((Qpoly (c p) (ZMod.χ₄ (p : ZMod 4) : ℂ)).eval x)⁻¹) ∧
    a ≠ 1 ∧
    (∀ n : ℕ, χ (n : ZMod (2 ^ (4 * k + 8))) = (ZMod.χ₄ (n : ZMod 4) : ℂ)) ∧
    FPRS.SatisfiesWith a g
      { N := 2 ^ (4 * k + 8), hN := Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero),
        d₁ := 2, d₂ := 1, μ := ![0, 1], ν := ![1 / 2], ε := 1, χ := χ,
        F := fun p => Qpoly (c p) (ZMod.χ₄ (p : ZMod 4) : ℂ) } ∅ ∧
    ∃ σ : ℝ, 21 / 40 < σ ∧ σ < 23 / 40 ∧ g σ = 0
```

(The sum index is renamed `j` because `k` is now bound in the outer scope.) If you keep the
current form, it is correct as it stands.

### 4. `⁻¹` of zero in Axiom 3 (severity: **cosmetic**, no change needed)

In Lean `0⁻¹ = 0`. So Axiom 3 on its own would allow a factor `F_p(p^{-s}) = 0`, and that would
force `L s = 0`. Axiom 4b excludes this: `|α| ≤ 1 < |p^s|` for `σ > 1`. `Satisfies` is the
conjunction of the axioms, so nothing changes. If you want Axiom 3 to stand on its own, add
`(∀ s : ℂ, 1 < s.re → ∀ p : Nat.Primes, (D.F p).eval ((p : ℂ) ^ (-s)) ≠ 0)`.

### 5. FPRS says "a positive integer `d`" (severity: **cosmetic**, no change)

FPRS Axiom 2 says the degree is a positive integer, but its comments call `1` "a degree 0
`L`-function". `Data` does not require `0 < d`. This is immaterial here, since `d = 4`, and leaving
`d = 0` allowed matches FPRS's own usage.

### 6. Stale `Main.lean` and docstrings (severity: **cosmetic**, expected before the proofs exist)

`Main.lean` still says "Assembly of Theorem 1.2 (i)–(iv)". Its `refine` targets the old statement
(`hD`, with no FPRS clause, and `t` without `p = 2 → t = 0`), so it will not check against the new
`MainStatement`. `OurAxioms.lean` lists lemmas from the old proof. The "Formal verification"
paragraph of `selberg-d4.tex` still says Theorem 1.5 is outside the formalization.

### 7. Optional: (iv) `∑ c_p²/p < ∞` (severity: **cosmetic / scope**)

The d4 statement had `Selberg.DiagonalLaw a 0`, but this one drops it. That is consistent with
"(i)–(iii)". The `a(p) = c_p` are the same as in d4 and the block is unchanged, so `diag_bounded`
should carry over. Adding `Selberg.DiagonalLaw a 0 ∧` back would cost little and would give the
first half of 1.5 (iv).

---

## Checked and correct (no change)

* **`Inputs.lean`**: the only differences from `lean_d4/SelbergD4/Inputs.lean` are the namespace,
  `SD4` → `SF`, and one docstring word (`SD4.main` → `SF.main`). Its meaning is unchanged.
* **`GammaR` and `GammaC`**: these are `π^{-s/2}Γ(s/2)` and `2(2π)^{-s}Γ(s)`, the normalizations
  §13 states (FPRS does not define them in this file). Each `cpow` has a positive real base, so it
  is the principal `exp(z log b)`. `(N:ℂ)^(s/2)` is the principal `N^{s/2}` because `N > 0`.
* **Gamma poles**: Mathlib's `Complex.Gamma (-n) = 0`. `Regular` excludes exactly `s+μ_j ∈ -2ℕ`
  (the poles of `Γ(z/2)`) and `s+ν_k ∈ -ℕ`. At an irregular point not in `S ∪ refl S`, `Λ` is
  *not* free: it is differentiable on an open set in which the irregular points are isolated, so
  its value is the continuous extension. This forces `L` to cancel the gamma pole there, which is
  what FPRS 2a requires (a bounded Λ has no pole). At `ζ`'s pole `s = 0`, the point `0` lies in
  `refl {1}`, as in Corollary 1.6.
* **The set `S ∪ refl S`**: Λ is meromorphic, so by 2b its poles lie in `S ∪ refl S`. So
  `DifferentiableOn` off that set is a *consequence* of FPRS under the paper's reading, not a
  strengthening. Values of `Λ` on `S` are unconstrained, but they enter nothing. The FE uses
  `conj (Λ (1 - conj s))`, which is FPRS's `\overline Λ(1-s)` (l. 589). The strip bound is uniform
  at distance `≥ δ` from `S ∪ refl S`.
* **Axiom 1**: `LSeriesSummable` in `ℂ` means absolute summability, since the space is
  finite-dimensional. `L = LSeries a` for `σ > 1`, and `L` is holomorphic on the connected set
  `Sᶜ`, so `L` is the continuation.
* **Axiom 3**: `HasProd` is unconditional convergence of the partial products, and
  `∑‖u_p − 1‖ < ∞` is absolute convergence. 3a and 3b quantify over primes, and `natDegree` of a
  polynomial with constant term 1 is the degree.
* **Axiom 4**: in 4b, `m.sum + d_p ≤ d` is the truncation-free form of `∑ m_j ≤ d − d_p`. The
  multiset equality matches the `α_j` and `m_j` with multiplicity. At `p = 2`, take `α = m = ∅`.
* **Axiom 5**: in 5a, `χ(p) = 0` at `p ∣ N` (a `MulChar` sends non-units to 0), which is consistent
  with `deg F_p < d`. In 5c, requiring `∑ = (m : ℤ)` is implied by 4a and 5b (the real parts are
  integers and the imaginary part is 0), as FPRS's comment expects. `(-1 : ℂ)^m` is `zpow`, so it
  equals `±1`.
* **Statement data**: `μ = ![0,1]`, `ν = ![1/2]`, `ε = 1`, and `N = 2^{4k+8} = 256·(2^k)^4`. The
  `χ` clause determines `χ` uniquely as `χ₄` pulled back to `ZMod N` (it exists because `4 ∣ N`).
  It also gives `χ(−1) = χ₄(3) = −1 = (−1)^3`. `ZMod.χ₄ : MulChar (ZMod 4) ℤ` is cast to `ℂ`.
* **Local factor at `p = 2`**: `t = 0` together with `χ₄(2) = 0` gives the factor `1`. Without
  `t = 0` the factor would be `1 − tX`, which breaks 4b. `|t| ≤ 1/4` is stronger than the paper's
  `|c_p| < 1`, and the d4 proof gives it.
* **`g`, `a` and the Gu–Iskander data**: `g` is tied to `a` twice, through
  `Continuation.series` (with `(s−1)^0 = 1`) and through FPRS Axiom 1, with `L = g`. `A` is
  constrained only by its degree. The FPRS gamma factor is `4√2·(16π²)^{-s}Γ(2s)·N^{s/2}`, which
  equals `4√2·(B/π²)^sΓ(2s)` with `B = Y²`, so `A = archY` from d4 is consistent with it. With real
  coefficients, `ε = 1` in the conjugated FE is (i)'s `Λ_χ(s) = Λ_χ(1−s)`.
* **Redundant clauses**: `a ≠ 1` follows from the zero, since `a = 1` would force `g ≡ 1`. It is
  harmless.
