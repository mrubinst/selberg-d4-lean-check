# Lean verification of a degree-4 Selberg-class function with zeros off the critical line, and of a variant satisfying the axioms of Farmer, Pitale, Ryan and Schmidt

Lean 4 formalizations of the existence statements of Theorem 1.2 (`lean/`, `SD4.main`) and Theorem 1.5 (`lean-fprs/`, `SF.main`: a
function that also satisfies the axioms of Farmer, Pitale, Ryan and Schmidt) of the paper in `paper/`, and independent checks of them (fresh build, `#print axioms`, kernel replay, six kernels on the export,
`lake comparator --paranoid`). Status page: https://mrubinst.github.io/selberg-d4-lean-check/

This repository holds the page, the Lean sources, the check scripts (`lean/check/`, `lean-fprs/check/`), the logs and the stage
logs (Theorem 1.5: `fprs/`). It reports only our own runs.

The directory `gi/` is an unmodified copy of Gu and Iskander's Lean library (Apache License 2.0) at the commit our proof uses, which is no longer on GitHub; see `THIRD_PARTY.md`.

To rebuild: install elan, then `cd lean && lake exe cache get && lake build SelbergD4` (Lean v4.35.0, pinned in `lean/lean-toolchain`), and likewise
`cd lean-fprs && lake exe cache get && lake build SelbergFPRS`.
