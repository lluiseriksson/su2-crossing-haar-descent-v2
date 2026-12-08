#!/usr/bin/env python3
"""Exact zero-float rational/symbolic verification suite for ARR-2026-5V5K6T6DQT9J8SY6 (v2).

All algebra uses SymPy exact rationals / symbolic rings and Python `fractions.Fraction`.
Zero floating-point literals, libraries, or evaluations appear anywhere in this module.
"""
from __future__ import annotations

import json
import pathlib
from fractions import Fraction
import sympy as sp

I = sp.I
HALF = sp.Rational(1, 2)
QUARTER = sp.Rational(1, 4)

# Standard Pauli matrices sigma_1, sigma_2, sigma_3 and anti-Hermitian su(2) basis X_k = (i/2) sigma_k
SIGMA_1 = sp.Matrix([[0, 1], [1, 0]])
SIGMA_2 = sp.Matrix([[0, -I], [I, 0]])
SIGMA_3 = sp.Matrix([[1, 0], [0, -1]])
IDENT_2 = sp.eye(2)

X1 = (I * HALF) * SIGMA_1
X2 = (I * HALF) * SIGMA_2
X3 = (I * HALF) * SIGMA_3
PAULI_BASIS = (X1, X2, X3)


def tr2(M: sp.Matrix) -> sp.Expr:
    """Normalized fundamental trace tr_2(M) = (1/2) Tr(M)."""
    return sp.expand(HALF * (M[0, 0] + M[1, 1]))


def quat_to_su2(q0, q1, q2, q3) -> sp.Matrix:
    """Isomorphism S^3 -> SU(2): g(q) = q0 I + i (q1 sigma_1 + q2 sigma_2 + q3 sigma_3)."""
    return sp.Matrix([
        [q0 + I * q3, q2 + I * q1],
        [-q2 + I * q1, q0 - I * q3],
    ])


def quat_inv(q0, q1, q2, q3) -> sp.Matrix:
    """Inverse on unit sphere S^3: g(q)^{-1} = g(q0, -q1, -q2, -q3) = g(q)^*."""
    return quat_to_su2(q0, -q1, -q2, -q3)


def su2_inv(U: sp.Matrix) -> sp.Matrix:
    """Adjugate inverse for det(U) = 1: [[d, -b], [-c, a]]."""
    return sp.Matrix([[U[1, 1], -U[0, 1]], [-U[1, 0], U[0, 0]]])


def double_factorial_odd(k: int) -> int:
    """(2k - 1)!! for k >= 0 (with (-1)!! = 1)."""
    res = 1
    for m in range(1, k + 1):
        res *= 2 * m - 1
    return res


def s3_monomial_haar(a: int, b: int, c: int, d: int) -> sp.Rational:
    """Exact normalized Haar integral of q0^a q1^b q2^c q3^d over S^3."""
    if (a % 2) or (b % 2) or (c % 2) or (d % 2):
        return sp.Integer(0)
    p, q, r, s = a // 2, b // 2, c // 2, d // 2
    n = p + q + r + s
    num = (
        double_factorial_odd(p)
        * double_factorial_odd(q)
        * double_factorial_odd(r)
        * double_factorial_odd(s)
    )
    den = (2 ** n) * sp.factorial(n + 1)
    return sp.Rational(num, int(den))


def integrate_s3_poly(expr: sp.Expr, qvars: tuple[sp.Symbol, sp.Symbol, sp.Symbol, sp.Symbol]) -> sp.Expr:
    """Integrate a polynomial in (q0, q1, q2, q3) over normalized Haar measure on S^3."""
    poly = sp.Poly(sp.expand(expr), *qvars)
    total = sp.Integer(0)
    for (a, b, c, d), coeff in poly.terms():
        m = s3_monomial_haar(a, b, c, d)
        if m != 0:
            total += coeff * m
    return sp.expand(total)


def verify_suite_1_pauli_and_fierz() -> dict:
    """Suite 1: Pauli normalization, Lie brackets, Cayley-Hamilton, and Fierz scaling law."""
    for idx, A in enumerate(PAULI_BASIS, 1):
        assert A + A.H == sp.zeros(2, 2), f"X{idx} not anti-Hermitian"
        assert sp.expand(A * A + QUARTER * IDENT_2) == sp.zeros(2, 2)
        assert tr2(A * A) == -QUARTER
    for j, Aj in enumerate(PAULI_BASIS):
        for k, Ak in enumerate(PAULI_BASIS):
            expected = -QUARTER if j == k else sp.Integer(0)
            assert tr2(Aj * Ak) == expected
    # Commutators: [X_1, X_2] = -X_3, cyclic
    assert sp.expand(X1 * X2 - X2 * X1 + X3) == sp.zeros(2, 2)
    assert sp.expand(X2 * X3 - X3 * X2 + X1) == sp.zeros(2, 2)
    assert sp.expand(X3 * X1 - X1 * X3 + X2) == sp.zeros(2, 2)

    u0, u1, u2, u3 = sp.symbols("u0 u1 u2 u3")
    v0, v1, v2, v3 = sp.symbols("v0 v1 v2 v3")
    lam = sp.Symbol("lam")
    U = quat_to_su2(u0, u1, u2, u3)
    V = quat_to_su2(v0, v1, v2, v3)
    Vinv = quat_inv(v0, v1, v2, v3)
    assert sp.expand(U + quat_inv(u0, u1, u2, u3) - 2 * tr2(U) * IDENT_2) == sp.zeros(2, 2)
    assert sp.expand(2 * tr2(U) * tr2(V) - (tr2(U * V) + tr2(U * Vinv))) == 0

    lhs = sum(tr2(U * (lam * A) * V * (lam * A)) for A in PAULI_BASIS)
    rhs_skein = lam**2 * (-QUARTER * tr2(U * V) - HALF * tr2(U * Vinv))
    rhs_fact = lam**2 * (QUARTER * tr2(U * V) - tr2(U) * tr2(V))
    assert sp.expand(lhs - rhs_skein) == 0
    assert sp.expand(lhs - rhs_fact) == 0

    return {
        "pauli_trace_sq": "-1/4",
        "commutator_sign": "[X_j, X_k] = -eps_{jkl} X_l",
        "scaled_fierz_coeffs": {"direct": "-lam^2/4", "reverse": "-lam^2/2"},
        "lambda_1_coeffs": {"direct": "-1/4", "reverse": "-1/2"},
        "lambda_2_coeffs": {"direct": "-1", "reverse": "-2"},
    }


def verify_suite_2_chart_intertwining_and_descent() -> dict:
    """Suite 2: Three-tier chart bijection, intertwining, commutation, and gamma(0)!=I counterexample."""
    def rquat(a, b, c, d, denom):
        return quat_to_su2(sp.Rational(a, denom), sp.Rational(b, denom), sp.Rational(c, denom), sp.Rational(d, denom))

    pts = [
        rquat(1, 2, 2, 0, 3),
        rquat(2, -1, 2, 0, 3),
        rquat(3, 0, 4, 0, 5),
        rquat(1, 1, 1, 1, 2),
        rquat(2, 3, 6, 0, 7),
        rquat(1, -2, 0, 2, 3),
    ]
    a1, a2, a3, a4, alpha, beta = pts
    g_phys = rquat(4, 0, 0, 3, 5)
    g0 = rquat(0, 3, 4, 0, 5)
    g1 = rquat(2, 1, -2, 0, 3)
    gam = rquat(1, 2, -2, 0, 3)
    eta = rquat(3, -4, 0, 0, 5)

    v0 = a2 * su2_inv(a4)
    v1 = a1 * su2_inv(a3)
    h = a4 * su2_inv(a3)

    assert sp.expand(v1 * a3 - a1) == sp.zeros(2, 2)
    assert sp.expand(v0 * h * a3 - a2) == sp.zeros(2, 2)
    assert sp.expand(h * a3 - a4) == sp.zeros(2, 2)

    a1p, a2p, a3p, a4p = a1 * g_phys, a2 * g_phys, a3 * g_phys, a4 * g_phys
    assert sp.expand(a2p * su2_inv(a4p) - v0) == sp.zeros(2, 2)
    assert sp.expand(a1p * su2_inv(a3p) - v1) == sp.zeros(2, 2)
    assert sp.expand(a4p * su2_inv(a3p) - h) == sp.zeros(2, 2)

    a1e, a2e, a3e, a4e = a1 * g1, a2 * g0, a3 * g1, a4 * g0
    assert sp.expand(a2e * su2_inv(a4e) - v0) == sp.zeros(2, 2)
    assert sp.expand(a1e * su2_inv(a3e) - v1) == sp.zeros(2, 2)
    assert sp.expand(a4e * su2_inv(a3e) - h) != sp.zeros(2, 2)

    W4 = tr2(su2_inv(a3) * beta * a2 * su2_inv(a4) * alpha * a1)
    W2 = tr2(beta * v0 * alpha * v1)
    assert sp.expand(W4 - W2) == 0

    def T0(cfg, g):
        x1, x2, x3, x4 = cfg
        return (x1, x2 * (su2_inv(x4) * g * x4), x3, x4)

    def T1(cfg, g):
        x1, x2, x3, x4 = cfg
        return (x1 * (su2_inv(x3) * g * x3), x2, x3, x4)

    def r_map(cfg):
        x1, x2, x3, x4 = cfg
        return (x2 * su2_inv(x4), x1 * su2_inv(x3))

    cfg = (a1, a2, a3, a4)
    r_T0 = r_map(T0(cfg, gam))
    assert sp.expand(r_T0[0] - v0 * gam) == sp.zeros(2, 2)
    assert sp.expand(r_T0[1] - v1) == sp.zeros(2, 2)
    r_T1 = r_map(T1(cfg, eta))
    assert sp.expand(r_T1[0] - v0) == sp.zeros(2, 2)
    assert sp.expand(r_T1[1] - v1 * eta) == sp.zeros(2, 2)
    c01 = T0(T1(cfg, eta), gam)
    c10 = T1(T0(cfg, gam), eta)
    for m1, m2 in zip(c01, c10):
        assert sp.expand(m1 - m2) == sp.zeros(2, 2)

    # Witness W4: gamma(0) != I counterexample for nonlinear F(v0) = tr_2(v0)^2
    t = sp.Symbol("t")
    g_base = quat_to_su2(sp.Rational(3, 5), sp.Rational(4, 5), 0, 0)
    tr_shifted = tr2(g_base * (IDENT_2 + t * X1))
    tr_unshifted = tr2(IDENT_2 + t * X1)
    d_unshifted = sp.diff(tr_unshifted**2, t).subs(t, 0)
    d_shifted = sp.diff(tr_shifted**2, t).subs(t, 0)
    assert d_unshifted == 0
    assert d_shifted == sp.Rational(-12, 25)

    return {
        "W4_equals_W2_at_witness": str(W4),
        "W4_gamma0_counterexample": {
            "g_base_quat": ["3/5", "4/5", "0", "0"],
            "d_left_invariant_at_I": str(d_unshifted),
            "d_shifted_curve_at_0": str(d_shifted),
        },
    }


def verify_suite_3_discrepancy_and_outer_gauge() -> dict:
    """Suite 3: Exact C_q - C_DHK formula, h in {+I,-I} coincidence, outer-vertex gauge dichotomy, Witness W3."""
    def rquat(a, b, c, d, denom):
        return quat_to_su2(sp.Rational(a, denom), sp.Rational(b, denom), sp.Rational(c, denom), sp.Rational(d, denom))

    a1 = rquat(1, 2, 2, 0, 3)
    a2 = rquat(2, -1, 2, 0, 3)
    a3 = rquat(3, 0, 4, 0, 5)
    a4 = rquat(1, 1, 1, 1, 2)
    alpha = rquat(2, 3, 6, 0, 7)
    beta = rquat(1, -2, 0, 2, 3)

    v0 = a2 * su2_inv(a4)
    v1 = a1 * su2_inv(a3)
    h = a4 * su2_inv(a3)

    W4 = tr2(su2_inv(a3) * beta * a2 * su2_inv(a4) * alpha * a1)
    Wq_rev = tr2(beta * v0 * su2_inv(v1) * su2_inv(alpha))
    Wdhk_rev = tr2(su2_inv(a3) * beta * a2 * su2_inv(a1) * su2_inv(alpha) * a4)
    Wdhk_rev_h = tr2(h * beta * v0 * h * su2_inv(v1) * su2_inv(alpha))
    assert sp.expand(Wdhk_rev - Wdhk_rev_h) == 0

    Cq = sum(tr2(beta * v0 * A * alpha * v1 * A) for A in PAULI_BASIS)
    Cdhk = sum(tr2(su2_inv(a3) * beta * a2 * A * su2_inv(a4) * alpha * a1 * A) for A in PAULI_BASIS)

    assert sp.expand(Cq - (-QUARTER * W4 - HALF * Wq_rev)) == 0
    assert sp.expand(Cdhk - (-QUARTER * W4 - HALF * Wdhk_rev)) == 0
    assert sp.expand(Cq - (QUARTER * W4 - tr2(beta * v0) * tr2(alpha * v1))) == 0
    assert sp.expand(Cdhk - (QUARTER * W4 - tr2(beta * v0 * h) * tr2(alpha * v1 * su2_inv(h)))) == 0
    assert sp.expand((Cq - Cdhk) - (tr2(beta * v0 * h) * tr2(alpha * v1 * su2_inv(h)) - tr2(beta * v0) * tr2(alpha * v1))) == 0

    h_w3 = quat_to_su2(0, 1, 0, 0)
    a1_w3, a2_w3, a3_w3, a4_w3 = IDENT_2, h_w3, IDENT_2, h_w3
    v0_w3 = a2_w3 * su2_inv(a4_w3)
    v1_w3 = a1_w3 * su2_inv(a3_w3)
    assert v0_w3 == IDENT_2 and v1_w3 == IDENT_2
    W4_w3 = tr2(su2_inv(a3_w3) * a2_w3 * su2_inv(a4_w3) * a1_w3)
    Wq_rev_w3 = tr2(v0_w3 * su2_inv(v1_w3))
    Wdhk_rev_w3 = tr2(h_w3 * v0_w3 * h_w3 * su2_inv(v1_w3))
    Cq_w3 = -QUARTER * W4_w3 - HALF * Wq_rev_w3
    Cdhk_w3 = -QUARTER * W4_w3 - HALF * Wdhk_rev_w3
    assert W4_w3 == 1
    assert Wq_rev_w3 == 1
    assert Wdhk_rev_w3 == -1
    assert Cq_w3 == sp.Rational(-3, 4)
    assert Cdhk_w3 == sp.Rational(1, 4)
    assert Cq_w3 - Cdhk_w3 == -1

    h3_og = quat_to_su2(sp.Rational(3, 5), sp.Rational(4, 5), 0, 0)
    a1_og, a2_og, a3_og, a4_og = IDENT_2, IDENT_2, h3_og, IDENT_2
    beta_og, alpha_og = h3_og, IDENT_2
    W4_og = tr2(su2_inv(a3_og) * beta_og * a2_og * su2_inv(a4_og) * alpha_og * a1_og)
    Wdhk_rev_og = tr2(su2_inv(a3_og) * beta_og * a2_og * su2_inv(a1_og) * su2_inv(alpha_og) * a4_og)
    Wq_rev_og = tr2(beta_og * a2_og * su2_inv(a4_og) * a3_og * su2_inv(a1_og) * su2_inv(alpha_og))
    assert W4_og == 1
    assert Wdhk_rev_og == 1
    assert Wq_rev_og == sp.Rational(-7, 25)
    assert Wq_rev_og - 1 == sp.Rational(-32, 25)

    h3_center = -IDENT_2
    Wq_rev_center = tr2(h3_center * IDENT_2 * IDENT_2 * h3_center * IDENT_2 * IDENT_2)
    assert Wq_rev_center == 1

    return {
        "W3_maximal_discrepancy": {
            "W4": str(W4_w3),
            "Wq_rev": str(Wq_rev_w3),
            "Wdhk_rev": str(Wdhk_rev_w3),
            "Cq": str(Cq_w3),
            "Cdhk": str(Cdhk_w3),
            "Cq_minus_Cdhk": str(Cq_w3 - Cdhk_w3),
        },
        "W3_outer_gauge_break": {
            "h3_quat": ["3/5", "4/5", "0", "0"],
            "W4_before_after": ["1", str(W4_og)],
            "Wdhk_rev_before_after": ["1", str(Wdhk_rev_og)],
            "Wq_rev_before_after": ["1", str(Wq_rev_og)],
            "Wq_rev_shift": str(Wq_rev_og - 1),
        },
    }


def verify_suite_4_symplectic_haar_and_collapse() -> dict:
    """Suite 4: Symplectic SU(2) Haar Lemma int g U g dmu_H(g) = -(1/2) U^{-1} and Orthogonal Collapse."""
    g0, g1, g2, g3 = sp.symbols("g0 g1 g2 g3")
    u0, u1, u2, u3 = sp.symbols("u0 u1 u2 u3")
    v0, v1, v2, v3 = sp.symbols("v0 v1 v2 v3")
    G = quat_to_su2(g0, g1, g2, g3)
    U = quat_to_su2(u0, u1, u2, u3)
    V = quat_to_su2(v0, v1, v2, v3)
    Uinv = quat_inv(u0, u1, u2, u3)
    Vinv = quat_inv(v0, v1, v2, v3)

    GUG = sp.expand(G * U * G)
    int_GUG = sp.Matrix([
        [integrate_s3_poly(GUG[r, c], (g0, g1, g2, g3)) for c in range(2)]
        for r in range(2)
    ])
    expected_GUG = -HALF * Uinv
    assert sp.expand(int_GUG - expected_GUG) == sp.zeros(2, 2)

    int_tr = integrate_s3_poly(tr2(G * U * G * V), (g0, g1, g2, g3))
    assert sp.expand(int_tr - (-HALF * tr2(Uinv * V))) == 0
    assert sp.expand(int_tr - (-HALF * tr2(U * Vinv))) == 0

    W = quat_to_su2(v0, v1, v2, v3)
    Winv = quat_inv(v0, v1, v2, v3)
    W4_uw = tr2(U * W)
    Wdhk_rev_uwh = tr2(G * U * G * Winv)
    Cdhk_uwh = -QUARTER * W4_uw - HALF * Wdhk_rev_uwh
    E_Wdhk_rev = integrate_s3_poly(Wdhk_rev_uwh, (g0, g1, g2, g3))
    E_Cdhk = integrate_s3_poly(Cdhk_uwh, (g0, g1, g2, g3))
    assert sp.expand(E_Wdhk_rev - (-HALF * W4_uw)) == 0
    assert sp.expand(E_Cdhk) == 0

    Wq_rev_single = tr2(U * G * G)
    E_Wq_single = integrate_s3_poly(Wq_rev_single, (g0, g1, g2, g3))
    E_Cq_single = -QUARTER * tr2(U) - HALF * E_Wq_single
    assert sp.expand(E_Wq_single - (-HALF * tr2(U))) == 0
    assert sp.expand(E_Cq_single) == 0

    Ginv = quat_inv(g0, g1, g2, g3)
    Wq_rev_petal = tr2(Ginv * U * Ginv * Winv)
    Cq_petal = -QUARTER * W4_uw - HALF * Wq_rev_petal
    E_Wq_petal = integrate_s3_poly(Wq_rev_petal, (g0, g1, g2, g3))
    E_Cq_petal = integrate_s3_poly(Cq_petal, (g0, g1, g2, g3))
    assert sp.expand(E_Wq_petal - (-HALF * W4_uw)) == 0
    assert sp.expand(E_Cq_petal) == 0

    return {
        "symplectic_haar_lemma": "int_{SU(2)} g U g dmu_H(g) = -(1/2) U^{-1}",
        "E_Cdhk_given_v0_v1": "0",
        "E_Cq_given_single_product": "0",
        "E_Cq_given_two_petals": "0",
    }


def verify_suite_5_witnesses_W1_W2_and_ward() -> dict:
    """Suite 5: Exact non-vacuous four-edge Ward witness W1 and two-petal contrast witness W2."""
    q0, q1, q2, q3 = sp.symbols("q0 q1 q2 q3")
    p0, p1, p2, p3 = sp.symbols("p0 p1 p2 p3")
    h0, h1, h2, h3 = sp.symbols("h0 h1 h2 h3")
    eps, eps1, eps2 = sp.symbols("eps eps1 eps2")

    Xmat = quat_to_su2(q0, q1, q2, q3)
    Ymat = quat_to_su2(p0, p1, p2, p3)
    Yinv = quat_inv(p0, p1, p2, p3)
    Hmat = quat_to_su2(h0, h1, h2, h3)
    Hinv = quat_inv(h0, h1, h2, h3)

    W4 = tr2(Xmat * Ymat)
    Wq_rev = tr2(Xmat * Yinv)
    Wdhk_rev = tr2(Hmat * Xmat * Hmat * Yinv)
    Cq = -QUARTER * W4 - HALF * Wq_rev
    Cdhk = -QUARTER * W4 - HALF * Wdhk_rev

    def int_xyh(expr):
        e1 = integrate_s3_poly(expr, (h0, h1, h2, h3))
        e2 = integrate_s3_poly(e1, (p0, p1, p2, p3))
        return integrate_s3_poly(e2, (q0, q1, q2, q3))

    rho_W1 = 1 + eps * tr2(Xmat) * tr2(Ymat)
    L4q_rho_W1 = eps * sum(tr2(Xmat * A) * tr2(Ymat * A) for A in PAULI_BASIS)
    assert sp.expand(L4q_rho_W1 - eps * QUARTER * (q1 * p1 + q2 * p2 + q3 * p3)) == 0

    norm_W1 = int_xyh(rho_W1)
    E_W4_W1 = int_xyh(rho_W1 * W4)
    E_Wq_rev_W1 = int_xyh(rho_W1 * Wq_rev)
    ward_lhs_W1 = int_xyh(L4q_rho_W1 * W4)
    ward_rhs_W1 = int_xyh(rho_W1 * Cq)
    E_Cdhk_W1 = int_xyh(rho_W1 * Cdhk)

    assert norm_W1 == 1
    assert sp.expand(E_W4_W1 - eps * sp.Rational(1, 16)) == 0
    assert sp.expand(E_Wq_rev_W1 - eps * sp.Rational(1, 16)) == 0
    assert sp.expand(ward_lhs_W1 - eps * sp.Rational(-3, 64)) == 0
    assert sp.expand(ward_rhs_W1 - eps * sp.Rational(-3, 64)) == 0
    assert ward_lhs_W1 == ward_rhs_W1
    assert E_Cdhk_W1 == 0

    rho_sp = 1 + eps * W4
    L4q_rho_sp = eps * Cq
    assert int_xyh(rho_sp) == 1
    assert int_xyh(L4q_rho_sp * W4) == 0
    assert int_xyh(rho_sp * Cq) == 0
    assert int_xyh(rho_sp * Cdhk) == 0

    rho_W2 = (1 + eps1 * tr2(Xmat)) * (1 + eps2 * tr2(Ymat))
    Wq_rev_petal = tr2(Hinv * Xmat * Hinv * Yinv)
    Wdhk_rev_petal = tr2(Xmat * Yinv)
    Cq_petal = -QUARTER * W4 - HALF * Wq_rev_petal
    Cdhk_petal = -QUARTER * W4 - HALF * Wdhk_rev_petal

    norm_W2 = int_xyh(rho_W2)
    E_W4_W2 = int_xyh(rho_W2 * W4)
    E_Wdhk_rev_W2 = int_xyh(rho_W2 * Wdhk_rev_petal)
    E_Wq_rev_W2 = int_xyh(rho_W2 * Wq_rev_petal)
    E_Cq_W2 = int_xyh(rho_W2 * Cq_petal)
    E_Cdhk_W2 = int_xyh(rho_W2 * Cdhk_petal)

    assert norm_W2 == 1
    assert sp.expand(E_W4_W2 - eps1 * eps2 * sp.Rational(1, 16)) == 0
    assert sp.expand(E_Wdhk_rev_W2 - eps1 * eps2 * sp.Rational(1, 16)) == 0
    assert sp.expand(E_Wq_rev_W2 - eps1 * eps2 * sp.Rational(-1, 32)) == 0
    assert E_Cq_W2 == 0
    assert sp.expand(E_Cdhk_W2 - eps1 * eps2 * sp.Rational(-3, 64)) == 0

    Ldhk_rho_W2 = eps1 * eps2 * sum(tr2(Xmat * A) * tr2(Ymat * A) for A in PAULI_BASIS)
    ward_dhk_lhs_W2 = int_xyh(Ldhk_rho_W2 * W4)
    assert sp.expand(ward_dhk_lhs_W2 - E_Cdhk_W2) == 0

    return {
        "W1_compensated_ward": {
            "eps_symbolic_lhs": "-3*eps/64",
            "eps_symbolic_rhs": "-3*eps/64",
            "eps_half_value": str(ward_lhs_W1.subs(eps, HALF)),
            "E_Cdhk_on_W1": "0",
        },
        "W1_single_product_collapse": {
            "ward_lhs": "0",
            "ward_rhs": "0",
            "E_Cdhk": "0",
        },
        "W2_two_petal_contrast": {
            "E_W4": "eps1*eps2/16",
            "E_Wdhk_rev": "eps1*eps2/16",
            "E_Wq_rev": "-eps1*eps2/32",
            "E_Cq": "0",
            "E_Cdhk": "-3*eps1*eps2/64",
            "eps1_eps2_half_E_Cdhk": str(E_Cdhk_W2.subs({eps1: HALF, eps2: HALF})),
            "ward_dhk_lhs_matches_rhs": True,
        },
    }


def verify_suite_6_rational_geodesic_profile() -> dict:
    """Suite 6: Exact rational points along h(theta) = exp(theta X_1) using Pythagorean parametrizations."""
    samples = [
        ("theta=0 (h=I)", Fraction(1, 1), Fraction(0, 1)),
        ("pyth (4/5,3/5)", Fraction(4, 5), Fraction(3, 5)),
        ("pyth (3/5,4/5)", Fraction(3, 5), Fraction(4, 5)),
        ("theta=pi (h=i*sigma_1)", Fraction(0, 1), Fraction(1, 1)),
        ("theta=2pi (h=-I)", Fraction(-1, 1), Fraction(0, 1)),
    ]
    rows = []
    for label, c, s in samples:
        assert c * c + s * s == 1
        Wdhk_rev = c * c - s * s
        Cq = Fraction(-3, 4)
        Cdhk = Fraction(-1, 4) - Fraction(1, 2) * Wdhk_rev
        diff = Cq - Cdhk
        assert diff == -s * s
        rows.append({
            "label": label,
            "c": str(c),
            "s": str(s),
            "Wdhk_rev": str(Wdhk_rev),
            "Cq": str(Cq),
            "Cdhk": str(Cdhk),
            "Cq_minus_Cdhk": str(diff),
        })
    return {"geodesic_rational_samples": rows}


def run_all() -> dict:
    return {
        "suite_1_pauli_and_fierz": verify_suite_1_pauli_and_fierz(),
        "suite_2_chart_intertwining_and_descent": verify_suite_2_chart_intertwining_and_descent(),
        "suite_3_discrepancy_and_outer_gauge": verify_suite_3_discrepancy_and_outer_gauge(),
        "suite_4_symplectic_haar_and_collapse": verify_suite_4_symplectic_haar_and_collapse(),
        "suite_5_witnesses_W1_W2_and_ward": verify_suite_5_witnesses_W1_W2_and_ward(),
        "suite_6_rational_geodesic_profile": verify_suite_6_rational_geodesic_profile(),
    }


def main() -> None:
    res = run_all()
    out_path = pathlib.Path(__file__).resolve().parent.parent / "data" / "exact_witnesses.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"EXACT VERIFY PASS: 6/6 suites verified; witnesses written to {out_path}")


if __name__ == "__main__":
    main()
