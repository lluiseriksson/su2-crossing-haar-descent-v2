"""Pytest suite for ARR-2026-5V5K6T6DQT9J8SY6 (v2) exact zero-float verification."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite_1_pauli_and_fierz() -> None:
    out = exact_verify.verify_suite_1_pauli_and_fierz()
    assert out["pauli_trace_sq"] == "-1/4"
    assert out["lambda_1_coeffs"] == {"direct": "-1/4", "reverse": "-1/2"}
    assert out["lambda_2_coeffs"] == {"direct": "-1", "reverse": "-2"}


def test_suite_2_chart_intertwining_and_descent() -> None:
    out = exact_verify.verify_suite_2_chart_intertwining_and_descent()
    assert out["W4_gamma0_counterexample"]["d_left_invariant_at_I"] == "0"
    assert out["W4_gamma0_counterexample"]["d_shifted_curve_at_0"] == "-12/25"


def test_suite_3_discrepancy_and_outer_gauge() -> None:
    out = exact_verify.verify_suite_3_discrepancy_and_outer_gauge()
    assert out["W3_maximal_discrepancy"]["Cq"] == "-3/4"
    assert out["W3_maximal_discrepancy"]["Cdhk"] == "1/4"
    assert out["W3_maximal_discrepancy"]["Cq_minus_Cdhk"] == "-1"
    assert out["W3_outer_gauge_break"]["Wq_rev_shift"] == "-32/25"


def test_suite_4_symplectic_haar_and_collapse() -> None:
    out = exact_verify.verify_suite_4_symplectic_haar_and_collapse()
    assert out["E_Cdhk_given_v0_v1"] == "0"
    assert out["E_Cq_given_single_product"] == "0"
    assert out["E_Cq_given_two_petals"] == "0"


def test_suite_5_witnesses_W1_W2_and_ward() -> None:
    out = exact_verify.verify_suite_5_witnesses_W1_W2_and_ward()
    assert out["W1_compensated_ward"]["eps_half_value"] == "-3/128"
    assert out["W1_compensated_ward"]["E_Cdhk_on_W1"] == "0"
    assert out["W1_single_product_collapse"]["ward_lhs"] == "0"
    assert out["W2_two_petal_contrast"]["E_Cq"] == "0"
    assert out["W2_two_petal_contrast"]["eps1_eps2_half_E_Cdhk"] == "-3/256"
    assert out["W2_two_petal_contrast"]["ward_dhk_lhs_matches_rhs"] is True


def test_suite_6_rational_geodesic_profile() -> None:
    out = exact_verify.verify_suite_6_rational_geodesic_profile()
    rows = out["geodesic_rational_samples"]
    assert len(rows) == 5
    assert rows[0]["Cq_minus_Cdhk"] == "0"
    assert rows[3]["Cq_minus_Cdhk"] == "-1"
    assert rows[4]["Cq_minus_Cdhk"] == "0"


def test_s3_haar_normalization_degree_4() -> None:
    q0, q1, q2, q3 = exact_verify.sp.symbols("q0 q1 q2 q3")
    norm_sq = q0**2 + q1**2 + q2**2 + q3**2
    assert exact_verify.integrate_s3_poly(1, (q0, q1, q2, q3)) == 1
    assert exact_verify.integrate_s3_poly(norm_sq, (q0, q1, q2, q3)) == 1
    assert exact_verify.integrate_s3_poly(norm_sq**2, (q0, q1, q2, q3)) == 1
