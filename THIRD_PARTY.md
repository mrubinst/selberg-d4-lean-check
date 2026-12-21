# Third-party code: Gu–Iskander's Lean library (`gi/`)

`gi/` is an unmodified copy of the repository of Alex Gu and Jonas Iskander (Lean formalization of their
results on the Selberg class), at commit `21907d939437288abdd4844a940c44a18998a55a` (18 December 2026),
git tree `ef45250e9d5fc9cf9d14fd106f1c6ceb91ce52d1`. It was produced with `git archive` of that commit; the
tree hash of `gi/` in this repository is the same `ef45250e…`, so the files are identical.

That commit is no longer on GitHub (the authors later rewrote the history of their repository), so the
copy is included here to let anyone rebuild our proof and repeat the check. Our Lean project `lean/`
refers to it by the path dependency `../gi/lean` (see `lean/lakefile.toml`).

The library is distributed under the Apache License, Version 2.0; its licence is in `gi/LICENSE`. We use
from it: the definitions of the Selberg class and of Selberg's conjectures
(`SelbergOrthogonality/Statement.lean`), the continuation of theta series, the Bessel functions, a divisor
bound, and some interval lemmas.
