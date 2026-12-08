# Verification Report — ARR-2026-5V5K6T6DQT9J8SY6 (v2)

- **Lean 4.36.0 standalone zero-Mathlib (`Init.Grind.Ring` only):**
  - `lean/Su2CrossingDescent.lean` compiles cleanly with `lean -DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
  - `lean/AuditAxioms.lean` audits all **32** theorems; every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **AST Zero-Float Exact Python/SymPy Verification:**
  - `src/ast_zero_float_audit.py`: `0` floating-point literals, calls, or forbidden libraries across `src/exact_verify.py` and `tests/test_su2_crossing_descent.py`.
  - `src/exact_verify.py`: `6/6` exact symbolic/rational suites verified, writing `data/exact_witnesses.json`.
  - `pytest -W error -v`: `8/8` tests pass.
- **PDF Presentation & Hygiene:**
  - `paper.pdf` compiles cleanly from `paper.tex` + `references.bib` + vector figures `figures/fig1_orthogonal_collapse.pdf` and `figures/fig2_discrepancy_and_gauge.pdf`, passes `check_pdf_presentation.py` with `0` errors, and contains `0` forbidden legacy-archive strings.
