# Linear module: notes

**Status: DONE (20 Dec 2026).** `SD4.correction_exists` is proved with no `sorry` in the module. Built on cpu162
(`tools/rbuild.sh Linear`): about 1 minute for the six files (11 + 9 + 10 + 8 + 9 + 10 s).
In this copy `#print axioms SD4.correction_exists` lists `sorryAx`. A dependency scan found that the
only `sorry`-carrying declarations reached are the black-box interfaces of other modules:
`gauss_pair` (Bessel), `Dw_props` and `Dw_measurable` (Dop), `kernel_bound` and `Lx_measurable` (Kernel).
The module's own lemmas use only `propext, Classical.choice, Quot.sound`.

## Files
- `SelbergD4/Linear.lean`: `Lin.isCorrection` (all five fields of `IsCorrection` for one good `Y`)
  and `correction_exists` (the constant is `C = 1010000 * C_K`, `C_K` from `kernel_bound`).
- `Linear/Basic.lean`: generic results (`integrable_tsum_of`, `measurable_tsum_of`, `aesm_tsum`);
  the structure `Good Y CK` (the conclusions of `kernel_bound` and `Dw_props` at one `Y`, plus
  `CK Y^{-0.996} ≤ 1/4`, `1 ≤ Y`); `Lk` (kernel cut off to `y > 0`); `Lstar` facts; `Dbd g A`
  (both parts of ‖g‖_* at most `A`); `Kin` (K on inputs), `Kd` (K on densities), `prod_int` (Fubini
  integrability for `g(x) L_x(y) w(y)` with `|w| ≤ c y^{-κ}`), `Kin_dbd`, `Kd_dbd`.
- `Linear/Series.lean`: `Kit` (iterates), `fz` = ∑ (-1)^k K^{k+1} z pointwise; `Kit_dbd`
  (`Dbd (K^{k+1} z) (A/2^k)`), `fz_dbd` (`Dbd f (2A)`, `A = ∑|z_n| ‖L_n‖_*`), `fz_eq`
  (`f = Kz - Kf` on `y > 0`), linearity `Kit_sub`, `fz_sub`, `InBounded.sub`.
- `Linear/Dpart.lean`: (8.14). `Dw_pt`: `|g(x) D_x({p})| ≤ 2500 S Φ_p(x)` with Φ_p the indicators
  of `[p - 101 p^θ, p]` times `p^{-θ}` (θ = θ₁, θ₂; no measurability of the ordinary set is needed);
  `Df_int` (`|Dg(p)| ≤ 505000 S`), `Df_wsum` (`∑_p (∫|g D_x({p})|) p^{-κ} ≤ (101/99) ∫ x^{-κ}|g|`).
- `Linear/Theta.lean`: `Tc` (the operator T), `Bt` (bound `y^κ G_t(y) ≤ Bt`), `Dapp_eq_tsum`,
  `Dseq_eq_tsum`, `Dapp_abs_le`, `gauss_scaled` (from `gauss_pair` by `y = Y² s`), `gauss_L` (5.3).
- `Linear/ThetaRel.lean`: `stepA` (∑ (Dz)_p G(p) = ∑ z_n D_n G, double series swap), `stepB`
  (∑ (Df)_p G(p) = ∫ f D_x G), `stepC` (∫ f G_t = t^{-2} H(1/t), via `f = Kz - Kf`, Fubini,
  (5.3)), `theta_split` (6.3).

## Remarks
- No interface problems. `z 0 = 0` is needed exactly where expected (`Lx Y 0 = 0`, but `G - D G = 1` at 0).
- `Dseq_bound` and `Lx_continuousOn` are not used.
- A leftover `SelbergD4/Linear/Scratch.lean` (axiom check) stays in the remote build directory
  `ws/a_Linear` because only build/grep commands may run there. Nothing imports it.
  It has been removed locally.
