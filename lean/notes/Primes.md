# Primes module notes

Status: DONE (20 Dec 2026). All four interface theorems proved, no sorry.
`#print axioms` on short_interval, block_card, block_mem, plant_small:
[propext, Classical.choice, Quot.sound].
Build of SelbergD4.Primes on cpu162 (deps cached): ~30 s wall (Count.lean ~8 s).

Files:
- SelbergD4/Primes/Count.lean: elementary part, conditional on
  `ThetaError : ϑ(x) - x = o(x^{101/200})` (adapted from ../lean/SelbergD10/Primes/Count.lean).
  `mem_primesIn`, `primesIn_eq_window`, `ThetaError.short_interval_aux` (e > 0),
  `ThetaError.short_interval` (interface form, via e = min ε 1).
  Proof: with y = u+H, |ϑ - id| ≤ (e/12) x^a, u^a ≤ u^{θ₂} ≤ 2H, y^a ≤ 2u^a ⇒ ϑ(y)-ϑ(u) ≥ (1-e/2)H;
  ϑ(y)-ϑ(u) ≤ K log y ≤ K(log u + log 2); and (1-e) log 2 ≤ (e/2) log u once u ≥ exp(2/e).
- SelbergD4/Primes.lean: `thetaError` from RH (RHPrimeError, exponent 1/2 + 1/200), `Pr_tendsto`,
  and the four interface theorems:
  - block_card: short_interval with ε = 1/2, u = P, H = P^{3/5}.
  - block_mem: P + P^{3/5} ≤ 2P, and 2P < Y since Y = P·Y^{1/5} and Y^{1/5} > 2 eventually.
  - plant_small: |c_q| ≤ P^β/#𝒫, P^{3/5} = P^β P^{1/20}, log P ≤ (δ/2) P^{1/20}
    (Selberg.log_rpow_small).

No interface problems.
Leftover: an unused SelbergD4/Primes/Scratch.lean (#print axioms check) remains in
ws/a_Primes on cpu162 (removed locally; nothing imports it).
