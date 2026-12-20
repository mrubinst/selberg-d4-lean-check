# Zeros module notes

**Status: DONE.** `SD4.real_zero` (SelbergD4/Zeros.lean) is proved with no `sorry` in the Zeros
files. `#print axioms SD4.real_zero` (scratch file, 20 Dec 2026) lists
`[propext, sorryAx, Classical.choice, Quot.sound]`; a dependency scan shows that the only
constants using `sorryAx` directly are the other modules' interface stubs:
`eulerCoeff_zero, localCoeff_at_zero, localCoeff_one, eulerCoeff_prime_pow, eulerCoeff_mul,
selberg_of_theta, mass_bound` (Euler), `block_mem, block_card` (Primes),
`Dw_props, taylor_D, Dw_measurable, ordinary_measurable` (Dop).
No interface problems found.

Build: `tools/sync.sh Zeros && tools/rbuild.sh Zeros` (each file ~8–14 s on cpu162; the 9 files
take about 1.5 min in total). rbuild's `tail -200` can cut off our errors under the noise of
other packages' warnings; I used a private wrapper (in /tmp, not part of the project) that runs the same
sandboxed `lake build` and greps for `^error: SelbergD4/Zeros`.

## Route (real σ only, IVT)
`F(σ) = gY σ` is evaluated at the FIXED points σ₋ = 53/100, σ₊ = 57/100 (both in (21/40, 23/40)),
not at β ± 1/log P. Then all Gamma factors are constants, and P^{β-σ} = Y^{±2/125} → ∞ / → 0.

* `gY σ = Λ(σ) q^{2σ} / Γ(2σ)` with `Λ(σ) = ∫_0^∞ t^{2σ-1} Θ(t) dt` (real, every real σ)
  [`gY_real`].
* `Θ(t) = H(t) + t^{-2} H(1/t)` (IsCorrection.dens), `H = hlow + R`, `hlow(t) = ∑_{n<Y} z_n G_t(n)`.
* `|R(t)| ≤ rE(t)` (ENNReal majorant: atoms n ≥ Y with |Δ_n G_t|, density with |Δ_x G_t|)
  [`R_le`]; summability uses `|Δ_x G_t| ≤ (2K₁/(qt)) x^{-κ}` [`Del_le_pt`].
* Tonelli + Lemma 10.1: `∫ rE(t) t^{α-1} ≤ KG(α) q^{-α}(Y^{κ-α/2-0.98}‖z‖ + Y^{κ-α/2}∫x^{-κ}|f|)`
  for α ∈ [0.86, 1.14] (`AlphaOK`) [`lint_rE_le`]. Joint measurability of `(x,t) ↦ D_x G_t`
  via `measurable_from_prod_countable_left` on `⌊x + 101 h⌋` [`Dapp_measurable`].
* The reflected half by `t ↦ 1/t` (`lintegral_comp_inv`, `integral_comp_inv`).
  `Λ(σ) = Γ(2σ)q^{-2σ}S(σ) + Γ(2-2σ)q^{-(2-2σ)}S(1-σ) + E`, `S(s) = ∑_{n<Y} z_n n^{-s}`,
  `|E| ≤ q^{-2σ}ε(2σ) + q^{-(2-2σ)}ε(2-2σ)` [`Lam_approx`].
* Coefficients (n < Y): a(n) = 1 at fourth powers, c_q at q·m⁴ (q in block), else 0
  [`a_support`, `a_fourth`, `a_qfourth`]; exactly
  S(σ) = Z_1(σ) + ∑_q c_q q^{-σ} Z_q(σ), Z_q = ∑_{1≤m, q m⁴<Y} m^{-4σ} [`Ssum_eq`].
* `|F(σ) - S(σ)| ≤ Err(σ, Y) → 0` for σ ∈ [0.53, 0.57] [`F_close`, `Err_tendsto`].
* Sign: S(0.57) ≥ 1 - Y^{-2/125}; S(0.53) ≤ 1 - 2^{-0.53}Y^{2/125} + Y^{2/125}·(Y^{1/5}/2)^{-1/8}ζ(3/2)
  [`S_plus`, `S_minus`]; IVT on Re gY [`real_zero_main`].

## Files (SelbergD4/Zeros/), all build
* Basic.lean    — Del (= Δ_x G_t), gamma integrals, joint measurability of Del.
* Pair.lean     — GoodY (facts from Dop), G'' (10.3), Taylor bound, pointwise bound.
* PairInt.lean  — (10.2): lintegral of |Del| t^{α-1}, weighted forms.
* Remainder.lean — hlow, rE, |H - hlow| ≤ rE, Tonelli bound on ∫ rE t^{α-1}.
* Value.lean    — gY at real σ, substitution t ↦ 1/t, Proposition 10.2 (`Lam_approx`).
* Coeffs.lean   — a(n) for n<Y, exact S formula, bounds for Z_q and block sums.
* Final.lean    — Err, Err → 0, `F_close`.
* Assemble.lean — S_plus/S_minus, eventual sign conditions, IVT: `real_zero_main`.
