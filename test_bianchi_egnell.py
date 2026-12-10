#!/usr/bin/env python3
"""
Adversarial verification & regression test suite for:
  Sharp Explicit Two-Sided Constants for the Bianchi-Egnell Sobolev Stability
  Inequality Across All Dimensions and Its Gaussian Log-Sobolev Limit
"""

import json
import math
import os
import subprocess
from fractions import Fraction
import pytest

import verify_zero_float as vzf


@pytest.fixture(scope="module")
def cert_data():
    path = os.path.join(os.path.dirname(__file__), "certificates_cycle11.json")
    assert os.path.exists(path), "Run verify_zero_float.py first to generate certificates_cycle11.json"
    with open(path, "r", encoding="utf-8") as f:
        return json.load(f)


def test_ast_zero_float_audit():
    audit = vzf.run_ast_audit(vzf.__file__)
    assert audit == (0, 0, 0), f"Zero-float AST audit failed: {audit}"


def test_C01_exact_Q_K2_witnesses(cert_data):
    c01 = cert_data["C01_exact_Q_K2"]
    assert set(c01.keys()) == {"3", "4", "6"}
    for d_str, expected_ub in [("3", 0.5180), ("4", 0.4374), ("6", 0.3336)]:
        rec = c01[d_str]
        ub = float(Fraction(rec["certified_upper_bound"]))
        spec = float(Fraction(rec["spectral_gap"]))
        assert ub < expected_ub
        assert ub < spec
        lo, hi = float(rec["q_exact_interval"][0]), float(rec["q_exact_interval"][1])
        assert lo <= hi <= ub


def test_C01_direct_function_call():
    c01 = vzf.certify_C01()
    assert c01["3"]["Q_exact"] == "26/21"
    assert c01["4"]["Q_exact"] == "85/64"
    assert c01["6"]["Q_exact"] == "7/5"


def test_C02_low_d_lower_bounds(cert_data):
    c02 = cert_data["C02_low_d_lower"]
    # Verify key low dimensions exceed advertised thresholds
    assert float(c02["3"]["c_BE_plus_cert_lb"]) > 0.01388
    assert float(c02["3"]["c_BE_all_cert_lb"]) > 0.01362
    assert float(c02["4"]["c_BE_plus_cert_lb"]) > 0.02118
    assert float(c02["4"]["c_BE_all_cert_lb"]) > 0.02044
    assert float(c02["5"]["c_BE_plus_cert_lb"]) > 0.02298
    assert float(c02["5"]["c_BE_all_cert_lb"]) > 0.02194
    assert float(c02["6"]["c_BE_plus_cert_lb"]) > 0.02306
    assert float(c02["6"]["c_BE_all_cert_lb"]) > 0.02184
    assert float(c02["7"]["c_BE_all_cert_lb"]) > 0.00848
    assert float(c02["8"]["c_BE_all_cert_lb"]) > 0.00313
    assert float(c02["10"]["c_BE_all_cert_lb"]) > 0.000381


def test_C03_universal_all_d_lower_bound(cert_data):
    c03 = cert_data["C03_all_d_uniform_lower"]
    assert c03["boxes_checked"] == 0
    assert c03["d_min_uniform_analytic"] == 10
    assert c03["beta_star_certified"] == "1/100000"
    assert float(c03["d_times_c_BE_all_unif_lb"]) > 1e-5
    assert float(c03["low_d_3_to_9_min_dc_lb"]) > 1e-5
    assert float(c03["Kpp_ub_on_0_half"][1]) < 0.0
    assert float(c03["K_tangent_at_0"][1]) < 0.0
    assert float(c03["K_tangent_at_half"][1]) < 0.0


def test_C04_multibubble_upper_bounds_shatter_literature(cert_data):
    c04 = cert_data["C04_multibubble_upper"]
    for d in [3, 4, 5, 6, 7, 8, 10, 20, 50, 100]:
        rec = c04[str(d)]
        ub = float(rec["certified_ub"])
        spec = 4.0 / (d + 4.0)
        twob = 2.0 - 2.0 ** (1.0 - 2.0 / d)
        lit_min = min(spec, twob)
        assert ub < lit_min * 0.87, f"d={d}: ub={ub} not >= 13% below lit_min={lit_min}"
        # Sanity: lower bound strictly below upper bound!
        assert 1e-5 / d < ub


def test_C05_gaussian_lsi_limit_upper_bound(cert_data):
    c05 = cert_data["C05_gaussian_lsi_upper"]
    four_ln2 = 4.0 * math.log(2.0)
    ub1 = float(c05["cosh_1param"]["certified_limsup_d_cBE_ub"])
    ub3 = float(c05["cosh_plus_alpha_3bubble"]["certified_limsup_d_cBE_ub"])
    assert ub1 < 2.33 < four_ln2
    assert ub3 < 2.30 < four_ln2
    assert ub3 < ub1


def test_two_sided_ordering_all_dimensions(cert_data):
    c02 = cert_data["C02_low_d_lower"]
    c04 = cert_data["C04_multibubble_upper"]
    for d in [3, 4, 5, 6, 7, 8, 10]:
        lb = float(c02[str(d)]["c_BE_all_cert_lb"])
        ub = float(c04[str(d)]["certified_ub"])
        assert 0.0 < lb < ub < 1.0


def test_gauss_quadratic_transform_agreement():
    import mpmath as mp
    mp.mp.dps = 30
    for d in [3, 4, 6, 10]:
        r = mp.mpf(1) / 2
        x_iv = vzf.iv_q(3, 4) ** vzf.iv_q(1, 2)
        g_quad = vzf.gamma0_from_x_point(d, x_iv)
        g_ref = ((1 - r * r) ** (mp.mpf(d - 2) / 4)) * mp.hyp2f1(mp.mpf(d - 2) / 4, mp.mpf(d) / 4, mp.mpf(d + 1) / 2, r * r)
        assert vzf.iv_lo(g_quad) <= g_ref <= vzf.iv_hi(g_quad)
        assert float(vzf.iv_hi(g_quad) - vzf.iv_lo(g_quad)) < 1e-9


def test_lean_standalone_build_and_zero_bad_axioms():
    lean_file = os.path.join(os.path.dirname(__file__), "BianchiEgnellStability.lean")
    if not os.path.exists(lean_file):
        pytest.skip("Lean file not present")
    res = subprocess.run(
        ["lean", "-DwarningAsError=true", lean_file],
        capture_output=True,
        text=True,
        timeout=120,
    )
    assert res.returncode == 0, f"Lean build failed:\n{res.stdout}\n{res.stderr}"
    for bad in ("sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert bad not in res.stdout, f"Forbidden axiom {bad} found in Lean output!"
    assert res.stdout.count("depends on axioms") + res.stdout.count("does not depend on any axioms") == 23
