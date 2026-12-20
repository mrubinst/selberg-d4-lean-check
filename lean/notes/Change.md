# Change module — notes

Status (20 Dec 2026): **done**. `change_bounds` and `z0_bounds` in `SelbergD4/Change.lean` are
proved, with no `sorry` in any Change file. `#print axioms` on both shows `sorryAx` only because
the Primes and Euler files in the cpu162 build copy (`ws/a_Change`) are still `sorry` stubs. The
Change files add no axioms of their own. Every Change lemma that does not use Primes/Euler
(`wsum_le`, `wsum_cube_le`, `mf_le_rpow`, `shiu_maj`, `T1_wsum`, `fourth_wsum`, `zeta4k_partial`,
`cubes_interval`, `T1_interval`, `fourth_interval`, `shiu_interval`, `block_card_le`,
`prod_sub_le_A/B`) has only propext, Classical.choice and Quot.sound.

## Files (all under `SelbergD4/`, namespace `SD4.ChangeAux` for internals)

| file | content |
|---|---|
| `Change/Basic.lean` | `mf f` (multiplicative function from local data `f p k`), weights `xw p = p^{-κ}`, `rpow_eq_prod_gen`, `sum_le_prod_local` (partial sums ≤ product of local sums, from d10), `mf_sum_le_exp`, splitting off `q^{v_q(n)}` (`mf_sum_vq_le` weighted, `mf_sum_Ioc_vq_le` on intervals), union bound `sum_ind_le_union`, counting lemma `card_le_of_spread`, `geom_choose_le` (∑_{k≥m} 4C(k+7,7)x^k ≤ 1024(2x)^m), `eventually_log_le` |
| `Change/Majorant.lean` | `LocMaj P S f` (local majorant: f≤1_{4∣j} off S, f p 1 ≤ 2, f ≤ 4C(j+7,7), S-primes > P, ∑_S f p 1 p^{-κ} ≤ 5); generic `gloc S h1`; `cubeInd`, `fourthInd`, `T1`; for LocMaj: `mf_le_tau8w`, `mf_le_rpow` (G(n) ≤ n^{1/500} if P ≥ 2^5000), `wsum_le` (∑ G n^{-κ} ≤ CW, (7.12)), `wsum_cube_le` (cube part ≤ 16384 CW/P, (7.17)); `shiu_maj` (Shiu (2.4) for any LocMaj, constant CS) |
| `Change/Diff.lean` | telescoping lemmas `prod_sub_le_A` (ε∏(β+γ)) and `prod_sub_le_B` (δ-gain, (7.14)); `Setup Y δ c c'`; `inQ`, `g1`, `gD` (= g of (7.11), with g(q) = max(|c|/δ,|c'|/δ) + |c−c'|/ε ≤ 2); `gD_locMaj`; pointwise `w_le_g` (7.13), `w_le_three` (\|w\| ≤ T1 + 2δεg + εg·cube), `w_supp` |
| `Change/Initial.lean` | `Setup0 Y μ`, `inB`, `G0`; pointwise `z0_le`: (n ≥ Y) \|z(0)_n\| ≤ 1_{n=k⁴} + μ G₀ + G₀·cube |
| `Change/Weighted.lean` | `T1_wsum` (∑ T1 n^{-κ} ≤ 0.083 ∑\|d_q\|q^{-κ}), `fourth_wsum` (≤ Y^{-1/4} Z3) |
| `Change/Zeta.lean` | `zeta4k_partial` (∑_{k≥2} k^{-4κ} ≤ 0.083: dyadic blocks with 2^{1/125} ≤ 1.00557, tail k>16), `zeta4_partial` (≤ π⁴/90 − 1) |
| `Change/CubesAux.lean`, `Change/Cubes.lean` | Lemma 8.1: `cubes_interval` (small q^j ≤ p^{1/20}: Shiu after division; large: counting k³∣n with k > p^{1/100}, m-trick for k > p^{1/4}) |
| `Change/Interval.lean` | `T1_interval` (Brun–Titchmarsh with ε' = η for k⁴ ≤ p^{1/200}, counting above), `fourth_interval` |
| `Change/Final.lean` | `shiu_interval` (Shiu on (X−p^θ, X]), `ev_P_ge`, `ev_real_ge`, `ev_quarter`, `block_card_le` (#𝒫 ≤ P^{3/5}+1, trivial count), `ev_hbsum` (∑_{𝒫} q^{-κ} ≤ 1) |
| `Change.lean` | assembly of `change_bounds` (C₁ = 3·CW + 4·CS + 3) and `z0_bounds` |

## Departures from the paper
* (7.17) is derived from the same pointwise three-term majorant as Lemma 8.2. That majorant is
  T₁ (terms n = k⁴q), plus 2δε g for composite cube-free r, plus ε g·1_{q³∣n, q>P}. The cube part
  is bounded by splitting off the exact power of q in the weighted sums.
* g(q) is a sum, not a maximum (so g(q) ≤ 2). This makes (7.13) a one-line induction:
  \|∏u − ∏v\| ≤ ε∏(β+γ).
* Lemma 8.1 is proved for any `LocMaj`. It uses G(n) ≤ n^{1/500}, which holds because the big
  local factors sit only at primes > P ≥ 2^5000. No general divisor bound is needed.
* Interface facts used: Euler: `localCoeff_zero/one/two`, `localCoeff_at_zero`,
  `localCoeff_abs_le`, `localCoeff_lip`, `eulerCoeff_zero`. Primes: `block_mem`, `plant_small`
  (only in `z0_bounds`). `block_card` is not used.

## Build
Build only through `/tmp/change_build.sh` (a 2-slot lock around `tools/rbuild.sh Change`; it
syncs first). `lake build SelbergD4.Change` succeeds.
Elaboration times on cpu162, one file at a time with `lake env lean`: Basic 33 s, Majorant 22 s,
Diff 41 s, Initial 14 s, Weighted 31 s, Zeta 13 s, CubesAux 17 s, Cubes 20 s, Interval 35 s,
Final 19 s, Change 25 s. Total about 4.5 min sequential.
