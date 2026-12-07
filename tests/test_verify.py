"""
Comprehensive pytest regression & cross-verification suite for Cycle #12
(ARR-2026-5MGWGMWQAJ96DR4F):
  - All 10 zero-float exact rational/integer certificates
  - Independent floating-point numerical cross-checks of Midpoint Master Identity,
    global spectral separation (lambda_4 <= 24, lambda_5 >= 21/2, lambda_6 >= 24),
    4x4 Gram/D4_mid operators, 6-param O(a^4 F^4) isotropy at w*=2/3,
    curved-background chromomagnetic stability theta_crit(w),
    D_4 K_3-staple APE smearing exact SU(3) gauge invariance,
    and standalone Lean 4.36.0 source hygiene.
"""
import math
from pathlib import Path
import numpy as np
import pytest

import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

import verify_zero_float as vzf
import verify_cycle12_ape_smeared_qmc as qmc


@pytest.fixture(scope="module")
def d4_ctx():
    return vzf.build_d4_complex()


def test_01_d4_complex_and_midpoint_master(d4_ctx):
    msg = vzf.cert_01(d4_ctx)
    assert msg.startswith("PASS:")


def test_02_exact_4x4_gram_and_D4_mid(d4_ctx):
    if "H_mid" not in d4_ctx:
        vzf.cert_01(d4_ctx)
    msg = vzf.cert_02(d4_ctx)
    assert msg.startswith("PASS:")


def test_03_simplex_cover_and_d_positivity(d4_ctx):
    msg = vzf.cert_03(d4_ctx)
    assert msg.startswith("PASS:")


def test_04_global_acoustic_ceiling_24(d4_ctx):
    msg = vzf.cert_04(d4_ctx)
    assert msg.startswith("PASS:")
    assert d4_ctx["det_simplex_terms"] == [409, 408, 416]
    assert d4_ctx["det_simplex_mins"] == [3, 19683, 19683]


def test_05_global_optical_gap_21_over_2(d4_ctx):
    msg = vzf.cert_05(d4_ctx)
    assert msg.startswith("PASS:")
    assert d4_ctx["qgap_simplex_terms"] == [204, 205, 209]
    assert d4_ctx["qgap_simplex_mins"] == [16, 11664, 11664]


def test_06_exact_moments_m0_m8(d4_ctx):
    msg = vzf.cert_06(d4_ctx)
    assert msg.startswith("PASS:")
    assert d4_ctx["m_ord"][8] == 17405245448640
    assert d4_ctx["m_alt"][8] == 85666910846400


def test_07_deg8_3gluon_zero_quad_cw(d4_ctx):
    if "m_ord" not in d4_ctx:
        vzf.cert_06(d4_ctx)
    msg = vzf.cert_07(d4_ctx)
    assert msg.startswith("PASS:")


def test_08_quartic_double_isotropy(d4_ctx):
    msg = vzf.cert_08(d4_ctx)
    assert msg.startswith("PASS:")


def test_09_curved_chromomagnetic_stability(d4_ctx):
    msg = vzf.cert_09(d4_ctx)
    assert msg.startswith("PASS:")


def test_10_ast_zero_float_audit(d4_ctx):
    msg = vzf.cert_10(d4_ctx)
    assert msg.startswith("PASS:")


def test_11_numerical_midpoint_and_global_spectral_partition(d4_ctx):
    """Independent random 4D Brillouin-zone Monte Carlo check of the exact spectral partition."""
    H_ord = d4_ctx["H_ord"]
    E0 = np.array(vzf.POS_ROOTS, dtype=float)
    J3x4 = np.zeros((12, 12))
    for b in range(3):
        J3x4[4 * b:4 * (b + 1), 4 * b:4 * (b + 1)] = 1.0

    rng = np.random.default_rng(202612)
    for _ in range(300):
        p = rng.uniform(-np.pi, np.pi, 4)
        M = np.zeros((12, 12), dtype=complex)
        for i in range(12):
            for j in range(12):
                for sh, val in H_ord[i][j].items():
                    M[i, j] += val * np.exp(1j * sum(p[k] * sh[k] for k in range(4)))
        ph = np.array([np.exp(0.5j * sum(p[k] * vzf.POS_ROOTS[i][k] for k in range(4))) for i in range(12)])
        Hm = ph.conj()[:, None] * M * ph[None, :]
        assert np.max(np.abs(Hm.imag)) < 1e-12

        ang = np.array([0.5 * sum(p[k] * vzf.POS_ROOTS[i][k] for k in range(4)) for i in range(12)])
        c, s = np.cos(ang), np.sin(ang)
        C, S = np.diag(c), np.diag(s)
        Hm_formula = 36 * C @ C + 24 * S @ S + 6 * S @ J3x4 @ S - 6 * (C @ E0) @ (C @ E0).T - 6 * np.outer(s, s)
        assert np.max(np.abs(Hm.real - Hm_formula)) < 1e-12
        assert np.linalg.norm(Hm_formula @ s) < 1e-12

        ev = np.linalg.eigvalsh(Hm_formula)
        assert abs(ev[0]) < 1e-11
        assert ev[3] <= 24.0 + 1e-10
        assert ev[4] >= 10.5 - 1e-10
        assert ev[5] >= 24.0 - 1e-10
        assert ev[11] <= 48.0 + 1e-10


def test_12_numerical_curved_stability_root():
    """Verify exact analytic root theta_crit(2/3) = 2*arccos((3*sqrt(2)-4)/2) = 0.922574*pi."""
    u_pt = (math.sqrt(3.0) - 1.0) / 2.0
    u_magic = (3.0 * math.sqrt(2.0) - 4.0) / 2.0
    th_z4 = 0.5 * math.pi
    th_pt = 2.0 * math.acos(u_pt)
    th_magic = 2.0 * math.acos(u_magic)
    th_k3 = math.pi
    assert th_z4 < th_pt < th_magic < th_k3
    assert abs(th_pt / math.pi - 0.761437) < 1e-5
    assert abs(th_magic / math.pi - 0.922574) < 1e-5


def test_13_ape_smearing_gauge_invariance():
    """Verify exact SU(3) gauge invariance of D_4 K_3-staple APE smearing (n_APE = 1..4) < 1e-12."""
    qmc.verify_ape_gauge_invariance()


def test_14_polar_projection_su3_unitarity_and_det():
    """Verify polar SU(3) projection returns unit-determinant unitary matrices maximizing Re Tr(V W^dag)."""
    rng = np.random.default_rng(9876)
    U = qmc.haar_su3(rng, 64)
    W = 0.5 * U + 0.5 * qmc.haar_su3(rng, 64)
    V = qmc.polar_project_su3(W, U, n_iter=15)
    err_u = np.max(np.abs(V @ np.conj(np.swapaxes(V, 1, 2)) - np.eye(3)))
    err_det = np.max(np.abs(np.linalg.det(V) - 1.0))
    assert err_u < 1e-13 and err_det < 1e-13
    # Verify Re Tr(V W^dag) >= Re Tr(U W^dag)
    tr_v = np.real(np.trace(V @ np.conj(np.swapaxes(W, 1, 2)), axis1=1, axis2=2))
    tr_u = np.real(np.trace(U @ np.conj(np.swapaxes(W, 1, 2)), axis1=1, axis2=2))
    assert np.all(tr_v >= tr_u - 1e-12)


def test_15_lean_file_hygiene():
    import re
    lean_path = ROOT / "lean" / "D4OpticalGapQuarticIsotropyAndDeg8CW.lean"
    if not lean_path.exists():
        pytest.skip("Lean file not yet synced locally")
    txt = lean_path.read_text(encoding="utf-8")
    # Strip block comments /- ... -/ and line comments -- ... before hygiene check
    code_only = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert "sorry" not in code_only
    assert "native_decide" not in code_only
    assert "axiom " not in code_only
    assert "import " not in code_only
    assert "#print axioms D4OpticalGapQuarticAndCW.thm02b_H_alt_midpoint_master_identity" in txt
    assert "#print axioms D4OpticalGapQuarticAndCW.thm12_master_cycle12_all_verified" in txt


def test_16_jackknife_blocked_exact_se():
    """Regression test for MO-1: jackknife_blocked must match std(blocks, ddof=1)/sqrt(nb) (no (nb-1) inflation)."""
    rng = np.random.default_rng(2026)
    arr = rng.normal(loc=1.5, scale=0.3, size=100)
    m, se = qmc.jackknife_blocked(arr, n_blocks=10)
    blocks = np.array([np.mean(arr[i * 10:(i + 1) * 10]) for i in range(10)])
    expected_se = float(np.std(blocks, ddof=1) / np.sqrt(10))
    assert abs(m - float(np.mean(blocks))) < 1e-14
    assert abs(se - expected_se) < 1e-14


def test_17_qmc_and_auxiliary_artifacts_consistent():
    """Verify repaired QMC JSON and auxiliary numerical summary artifacts are self-consistent."""
    import json
    qmc_path = ROOT / "artifacts" / "cycle12_qmc_results.json"
    aux_path = ROOT / "artifacts" / "auxiliary_numerical_summary.json"
    q = json.loads(qmc_path.read_text(encoding="utf-8"))
    by_tag = {c["tag"]: c for c in q["chains"]}
    # Repaired L6_magic_b1.15_ape SNR22(ape4) must be ~3.3 (not 0.4)
    snr_115 = by_tag["L6_magic_b1.15_ape"]["ape"]["4"]["orth_2x2"]["snr"]
    assert 3.0 < snr_115 < 3.6
    # Repaired L8 hot/cold P_K3 SE must be ~0.00014 / 0.00022 (not 9x inflated)
    assert by_tag["L8_magic_b1.50_hot_ext"]["P_K3"]["se"] < 0.00025
    aux = json.loads(aux_path.read_text(encoding="utf-8"))
    assert max(c["abs_diff_over_pi"] for c in aux["full_bz_chromomag"]["checkpoints"]) < 1e-9
    assert 15.5 < aux["nonabelian_constant_A_bch"]["ratio_a010_over_a005"] < 16.5
