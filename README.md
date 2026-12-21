# Lean verification of a degree-4 Selberg-class function with zeros off the critical line

Lean 4 formalization (`lean/`) of the existence statement of Theorem 1.2 of the paper in `paper/`, and an
independent check of it (fresh build, `#print axioms`, kernel replay, six kernels on the export,
`lake comparator --paranoid`). Status page: https://mrubinst.github.io/selberg-d4-lean-check/

This repository holds the page, the Lean sources, the check scripts (`lean/check/`), the logs and the stage
log. It reports only our own runs.

The directory `gi/` is an unmodified copy of Gu and Iskander's Lean library (Apache License 2.0) at the commit our proof uses, which is no longer on GitHub; see `THIRD_PARTY.md`.

To rebuild: install elan, then `cd lean && lake exe cache get && lake build SelbergD4` (Lean v4.35.0, pinned in `lean/lean-toolchain`).
