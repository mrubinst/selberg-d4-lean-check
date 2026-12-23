import SelbergFPRS.Params
import SelbergFPRS.Primes
import SelbergFPRS.Dop
import SelbergFPRS.Euler
import SelbergFPRS.Zeros.Assemble

/-!
# A real zero off the line (§10 at real `s = σ`)

Module **Zeros**. Uses the interfaces of Primes (`block_card`, `block_mem`, `plant_small`), Dop
(`Dw_props`, `taylor_D`, `Dw_measurable`), Euler (`mass_bound`, `selberg_of_theta`, coefficient
facts), and `IsCorrection` (Params) as a hypothesis on `T`, in particular its field `dens`
(the decomposition `Θ(t) = H(t) + t^{-2} H(1/t)`).

Sub-files (`SelbergFPRS/Zeros/`): `Basic` (the pair `Δ_x G_t`, measurability), `Pair` (Taylor
bound (10.3)), `PairInt` ((10.2)), `Remainder` (Tonelli, (10.9)–(10.10)), `Value` (`F` at real
`σ`, Proposition 10.2), `Coeffs` ((10.11) exactly), `Final` (`|F(σ) - S(σ)| ≤ Err → 0`),
`Assemble` (sign change at `σ = 53/100, 57/100` and the intermediate value theorem).

Original plan: Lemma 10.1 at real `σ`, Proposition 10.2 (`F(σ) = M(σ) + A(1-σ)/A(σ) M(1-σ)` for
`0.02 < σ < 0.98`), (10.11), (10.13)–(10.16) at `σ = β ± 1/log P`, the sign change
`F(β - 1/log P) < 0 < F(β + 1/log P)`, and the intermediate value theorem.
-/

noncomputable section
open Real Filter

namespace SF

/-- Theorem 1.2 (iii), real zero: `F` has a zero in `(21/40, 23/40)`. -/
theorem real_zero (C δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    ∀ᶠ Y : ℕ in atTop, ∀ T : (ℕ → ℝ) → (ℕ → ℝ), IsCorrection Y C T →
      ∀ c : ℕ → ℝ, Admissible Y δ c → (∀ q, |cPlant Y q| ≤ δ) → (∀ n, T (zIn Y c) n = c n) →
        ∃ σ : ℝ, 21 / 40 < σ ∧ σ < 23 / 40 ∧ gY Y (eulerCoeff (cTot Y c)) σ = 0 :=
  Zeros.real_zero_main C δ hδ0 hδ

end SF
