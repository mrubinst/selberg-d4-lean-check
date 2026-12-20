# Bessel module notes

Status (20 Dec 2026): DONE. `lake build SelbergD4.Bessel` succeeds on cpu162 (ws/a_Bessel), no sorry;
`#print axioms` on all five interface theorems: [propext, Classical.choice, Quot.sound].
Build time: Sonine.lean 6.6 s, Bessel.lean 9 s.

Files:
- `SelbergD4/Bessel.lean`: interface theorems + helpers.
- `SelbergD4/Bessel/Sonine.lean`: verbatim copy of `../lean/SelbergD10/Bessel/Sonine.lean`, namespace
  `SD4.BesselAux` (sharp decay `|J k u| ≤ C u^{-(2k-1)/4}` for `u ≥ μ_k + 1`, real `k ≥ 3/2`).

Proof route:
- `Jb_eq`: `Jb v = Selberg.J 2 ((v/2)^2)` (Γ(2+m) = (m+1)!).
- `deriv_Jb = -J 3 ((v/2)²) (v/2)`, `deriv_deriv_Jb = J 4 ((v/2)²) (v/2)² - J 3 ((v/2)²)/2`
  (Gu–Iskander `J_deriv`).
- `Jb_contDiff`: `J_smooth` composed with `(v/2)^2`.
- `Jb_abs_le_one`: Gu–Iskander `energy_bound` with k = 2 (Γ(2) = 1). `Jb_zero`: `J_zero`.
- `Jb_decay`: `Jk_sharp` for k = 2,3,4 at u = w², w = v/2 ≥ 2 gives `≤ K w^{-3/2}` for v ≥ 4;
  compactness on [0,4]; `v/2 ≥ (1+v)/3` for v ≥ 2.
- `gauss_pair`: integrable since |J| ≤ 1 and `s^0 e^{-πt s^{1/2}}` is integrable (Mathlib
  `integrableOn_rpow_mul_exp_neg_mul_rpow`); termwise integration
  (`integral_tsum_of_summable_integral_norm`) with `moment`: `∫ s^{j/2} e^{-b√s} = 2 (j+1)!/b^{j+2}`
  (Mathlib `integral_rpow_mul_exp_neg_mul_rpow`, p = 1/2); the sum is `(2/π²) t^{-2} exp(-π√a/t)`.

No interface problems.
