# Self-Contained Haar and Differential Descent at an SU(2) Crossing (v2)

**Canonical Record:** https://airr.science/papers/ARR-2026-5V5K6T6DQT9J8SY6/  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden · `editor@airr.science`)  
**Licenses:** Code MIT · Manuscript CC-BY-4.0 · Data/Metadata CC0-1.0

## Overview

Version 2 of `ARR-2026-5V5K6T6DQT9J8SY6` provides a completely self-contained analytic, Lean 4.36.0 (zero-Mathlib), and AST-audited zero-float SymPy treatment of Haar and differential descent at a four-edge SU(2) crossing:
- Explicit Pauli basis $X_k = (i/2)\sigma_k$, normalized trace $\mathrm{tr}_2 = \frac{1}{2}\mathrm{Tr}$, and $\lambda$-scaled Fierz closure $(-\lambda^2/4, -\lambda^2/2)$.
- Three-tier gauge chart $\Psi(a) = (v_0, v_1, h, a_3)$ separating physical 1-vertex gauge symmetry ($\mathrm{SU}(2)^3$) from extended 2-parameter symmetry ($\mathrm{SU}(2)^2$) with exact Haar pushforwards and $L^1$ quotient integration.
- Gauge-compensated flows $T_{0,t}^\gamma, T_{1,s}^\eta$ preserving $\mu_H^{\otimes 4}$ on all of $\mathrm{SU}(2)^4$, left-invariant differential descent with $\gamma(0) = I$ (plus Counterexample W4), and an unrestricted four-edge compensated-flow Ward identity for all $\Phi \in C^2(\mathrm{SU}(2)^4)$.
- Exact $C_q - C_{\mathrm{DHK}}$ discrepancy formula, outer-vertex gauge dichotomy, symplectic $\mathrm{SU}(2)$ quadratic Haar lemma $\int g U g\, d\mu_H(g) = -\frac{1}{2} U^{-1}$, Orthogonal Collapse Theorem, and four exact rational witnesses (W1--W4).

## Quick Verification

```bash
cd lean
lean -DwarningAsError=true -o Su2CrossingDescent.olean Su2CrossingDescent.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
