# The Riemann hypothesis, the orthogonality conjectures and the degree conjecture fail in the Selberg class

[![Lean](https://github.com/FireflySentinel/selberg-class-counterexamples/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/selberg-class-counterexamples/actions/workflows/lean.yml)

**Theorem.** For every integer $d\ge7$ there are primitive entire functions of degree $d$ in the Selberg class, with Euler factors that are reciprocals of polynomials of degree $d$ with distinct roots on the unit circle, for which Selberg's Conjectures A and B and the Riemann hypothesis fail. These functions have infinitely many zeros with real part greater than $1-2/d$, and they do not come from automorphic representations, contrary to the expectation that the Selberg class consists of automorphic $L$-functions.

The paper also disproves the conjecture of Piatetski-Shapiro on converse theorems with twists by characters, in every degree $d\ge23$ and in degree $9$ with the Riemann hypothesis for all twists, the degree conjecture, unique factorization into primitive functions, the Lindelöf and density hypotheses, the analogues of the theorems of Hardy and Selberg on zeros on the critical line, and the prime number theorem in the Selberg class. It constructs functions with real zeros arbitrarily close to $1$ in terms of the conductor, and non-automorphic functions in degrees $5$ and $9$ that satisfy the Riemann hypothesis.

## Lean formalization

The Lean 4 formalization in [`lean/`](lean/) disproves both conjectures using the construction in version 2 of the paper. The theorem numbers in the Lean files refer to that version.

To build the formalization, run

```
cd lean
lake exe mathlib/cache get && ./fetch-grh-cache.sh && lake build
```

The primes in short intervals are counted with the Riemann hypothesis, from the `grh-compact` edition of [lsernau/grh-lean](https://github.com/lsernau/grh-lean). `fetch-grh-cache.sh` downloads its compiled files for Linux x86_64. Without this step `lake build` compiles that package from source.

[`lean/SelbergChallenge.lean`](lean/SelbergChallenge.lean) states the formalized results over Mathlib alone.
