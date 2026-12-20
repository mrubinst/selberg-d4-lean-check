# Module Exceptional (Lemma 4.1): notes

**Status (20 Dec 2026): DONE.** `SD4.exceptional` is proved with no sorry.
`#print axioms SD4.exceptional` gives `[propext, Classical.choice, Quot.sound]`. The interface is unchanged.

## Files
- `SelbergD4/Exceptional.lean`: `Exc.per_Z` (the lemma on one interval `[Z, 1.001Z]`), `Exc.Zk`,
  `Exc.cover`, `Exc.cover_nat` (the cover of `[X,2X]` by 1000 intervals), and `exceptional`.
- `SelbergD4/Exceptional/Tools.lean`: general lemmas, Mathlib only:
  - `psi_mono`, `psi_nonneg`, `psi_sub` (`ψ(y)-ψ(x)` as a sum over `Ioc ⌊x⌋ ⌊y⌋`);
  - `card_proper_prime_pow_le`: if `(b-a)² ≤ a`, the proper prime powers in `(a,b]` number at most
    `log₂⌊b⌋`, because `n ↦ ord_{minFac n}(n)` is injective (two `j`th powers of distinct primes
    differ by at least `p^{j-1}`, and `(p^{j-1})² ≥ p^j > a ≥ (b-a)²`);
  - `psi_sub_le`: `ψ(b)-ψ(a) ≤ log b · (#primes in (a,b] + 2 log b)`;
  - `primes_card_le`: if `u ≤ u'` and `v ≤ u+h+1`, then `#primes(u',v] ≤ primeCountIn u h + 1`;
  - `volume_le_image`: an expanding map does not decrease outer measure (via Hausdorff measure
    `μH[1] = volume` and the 1-Lipschitz inverse `invFunOn`);
  - `card_le_volume`: disjoint unit intervals `[φ n, φ n + 1) ⊆ B` give `#N ≤ volume B`;
  - `volume_bad_le`: Chebyshev's inequality for (2.2). Integrability is proved here, which matters
    because the interval integral would be `0` for a non-integrable function. The integrand is
    measurable because `ψ` is monotone, and it is bounded on `[Z,2Z]`.
- `SelbergD4/Exceptional/Pointwise.lean`: `varpi Z = 0.997 Z^{θ₁}/Z`, `Fdev`, the structure `Good Z`
  (seven conditions that hold for large `Z`, `good_eventually`), and `pointwise`, which gives (4.2)–(4.3).

## Departures from the paper (constants only)
- The cover uses `[Z_k, 1.001 Z_k]` with `Z_k = X(1+k/1000)`, `k < 1000` (the paper: `[Z, 1.0005Z]`).
- `ϖ = 0.997 Z^{θ₁}/Z`, so `0.997 Z^{θ₁} ≤ ϖu' ≤ Z^{θ₁} ≤ h₁`. The deviation bound is `0.003 ϖZ`
  (the paper: `0.008`).
- Prime powers: at most `log₂ v` of them, each of weight `≤ log v` (the paper: `O(log² Z)`, the same).
- Measure: points where window 1 fails lie in the bad set `S` itself. Points where window 2 fails are
  mapped into `S` by `g(x) = x + 100x^{θ₁}`, which is expanding, so `|A₂| ≤ |g(A₂)| ≤ |S|`. Integers:
  `card_le_volume` with `φ = id` and with `φ = g`.
- Final constant: `|S| ≤ C₁/((0.003)²·0.997) · Z^{17/25} log² Z ≤ K' Z^{341/500}`, using
  `log² Z ≤ Z^{1/500}`.

## Lean pitfalls met
- `Aux` is a reserved file name (Windows), so the file is called `Tools.lean`.
- `2^1000` breaks `norm_num`/`linarith` (it exceeds Lean's exponent threshold of 256), so the
  condition `log Z ≥ 1000` is used instead.
- In `exceptional`, an `obtain ⟨k, hk, hkn⟩ := Exc.cover_nat …` hit "maximum recursion depth" inside
  the big context. It is replaced by `.choose`/`.choose_spec`.

## Build
On cpu162: `tools/rbuild.sh Exceptional`. The module's own files take about 40 s
(Tools 9 s, Pointwise 18 s, Exceptional 13 s).
