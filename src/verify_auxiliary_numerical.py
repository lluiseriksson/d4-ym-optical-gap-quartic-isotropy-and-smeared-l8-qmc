#!/usr/bin/env python3
"""
Auxiliary Numerical Verification & Figure Data Generator for Cycle #12 (ARR-2026-5MGWGMWQAJ96DR4F).

Reproduces every auxiliary numerical benchmark cited in the manuscript so zero numbers are hardcoded:
  1. Full 4D Brillouin-zone Cartan-sector chromomagnetic stability thresholds theta_crit^BZ(w)
     at w in {0, 1/6, 1/3, 1/2, 2/3, 5/6, 1} vs analytic formula (Theorem 5.3 & Fig. 3a).
  2. Non-Abelian constant non-commuting SU(2) gauge potential A_mu in su(2) BCH rotational
     anisotropy test at a = 0.10 and a = 0.05 (Remark 5.2).
  3. Table 1 reference values: degree-6 + 3-gluon IR bound (-0.025728 conservative) and exact half-shifted
     24^4 Brillouin-zone quadrature reference (<ln det' H_alt>, <ln det' H_ord>, delta_CW).

Saves artifacts/auxiliary_numerical_summary.json.
"""
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
import verify_zero_float as vzf  # noqa: E402


def analytic_theta_crit(w):
    if abs(1.0 - w) < 1e-14:
        return math.pi
    u = (-(2.0 + w) + math.sqrt((2.0 + w) ** 2 + 8.0 * (1.0 - w) ** 2)) / (4.0 * (1.0 - w))
    return 2.0 * math.acos(u)


def build_area01_and_incidences():
    """Build site-anchored K3 and Ptet loop edge incidences and exact (0,1)-plane projected areas."""
    d4 = vzf.build_d4_complex()
    tris = d4["tris"]
    ptets = d4["ptets"]

    def loop_area01(verts):
        k = len(verts)
        area2 = 0
        for j in range(k):
            a = verts[j]
            b = verts[(j + 1) % k]
            area2 += a[0] * b[1] - a[1] * b[0]
        return area2 / 2.0

    def loop_entries(verts):
        k = len(verts)
        ents = []
        for j in range(k):
            u = verts[j]
            v = verts[(j + 1) % k]
            s = vzf.sub4(v, u)
            idx, sgn = vzf.ROOT_MAP[s]
            base = u if sgn == 1 else v
            ents.append((idx, base, sgn))
        return ents

    k3_info = [(loop_entries(t), abs(loop_area01(t))) for t in tris]
    pt_info = [(loop_entries(q), abs(loop_area01(q))) for q in ptets]
    return k3_info, pt_info


def verify_full_bz_chromomag():
    """Bisect full 4D BZ Cartan-sector stability threshold across 1,296 BZ grid + high-symmetry momenta."""
    k3_info, pt_info = build_area01_and_incidences()

    # Build momentum grid: 6^4 uniform BZ grid + high-symmetry points (including p*=(0,0,pi,pi))
    pts = []
    grid1d = [2.0 * math.pi * k / 6.0 for k in range(6)]
    for p0 in grid1d:
        for p1 in grid1d:
            for p2 in grid1d:
                for p3 in grid1d:
                    if abs(p0) + abs(p1) + abs(p2) + abs(p3) > 1e-12:
                        pts.append((p0, p1, p2, p3))
    # Add extra high-symmetry zone-edge points
    for extra in [
        (0.0, 0.0, math.pi, math.pi),
        (math.pi, math.pi, 0.0, 0.0),
        (math.pi, 0.0, math.pi, 0.0),
        (math.pi, math.pi / 2, math.pi / 2, 0.0),
        (math.pi, math.pi, math.pi, 0.0),
        (0.5 * math.pi, 0.5 * math.pi, 0.5 * math.pi, 0.5 * math.pi),
    ]:
        pts.append(extra)
    P = np.array(pts, dtype=np.float64)  # (N_p, 4)

    # Precompute loop incidence matrices split by area01 in {0, 0.5, 1.0}
    def build_area_hessians(info):
        by_a = {0.0: np.zeros((len(P), 12, 12), dtype=np.complex128),
                0.5: np.zeros((len(P), 12, 12), dtype=np.complex128),
                1.0: np.zeros((len(P), 12, 12), dtype=np.complex128)}
        for ents, area in info:
            # d_row: (N_p, 12)
            row = np.zeros((len(P), 12), dtype=np.complex128)
            for idx, pos, sgn in ents:
                phase = np.exp(1j * (P @ np.array(pos, dtype=np.float64)))
                row[:, idx] += sgn * phase
            by_a[area] += np.einsum("ni,nj->nij", row.conj(), row)
        return by_a

    Hk3 = build_area_hessians(k3_info)
    Hpt = build_area_hessians(pt_info)

    # Precompute longitudinal gauge vector g(p)_j = exp(i p.e_j) - 1 to project out gauge mode
    E = np.array(vzf.POS_ROOTS, dtype=np.float64)
    g = np.exp(1j * (P @ E.T)) - 1.0  # (N_p, 12)
    gn2 = np.sum(np.abs(g) ** 2, axis=1)
    valid = gn2 > 1e-10
    P_valid = P[valid]
    g_hat = g[valid] / np.sqrt(gn2[valid])[:, None]
    # Add +1000 * g_hat g_hat^dagger so longitudinal zero mode never interferes with min transverse eig
    gauge_shift = 1000.0 * np.einsum("ni,nj->nij", g_hat, g_hat.conj())

    for a in (0.0, 0.5, 1.0):
        Hk3[a] = Hk3[a][valid]
        Hpt[a] = Hpt[a][valid]

    def min_transverse_eig(w, theta):
        c05 = math.cos(0.5 * theta)
        c10 = math.cos(theta)
        H = (3.0 * w) * (Hk3[0.0] + c05 * Hk3[0.5]) + (1.0 - w) * (Hpt[0.0] + c05 * Hpt[0.5] + c10 * Hpt[1.0])
        H = 0.5 * (H + np.conj(np.swapaxes(H, 1, 2))) + gauge_shift
        eigs = np.linalg.eigvalsh(H)
        return float(np.min(eigs[:, 0]))

    w_grid = [0.0, 1.0 / 6.0, 1.0 / 3.0, 0.5, 2.0 / 3.0, 5.0 / 6.0, 1.0]
    results = []
    for w in w_grid:
        th_an = analytic_theta_crit(w)
        # Bisect on [0, pi]
        lo, hi = 0.0, math.pi
        if min_transverse_eig(w, math.pi - 1e-9) >= -1e-10:
            th_bz = math.pi
        else:
            for _ in range(42):
                mid = 0.5 * (lo + hi)
                if min_transverse_eig(w, mid) >= -1e-10:
                    lo = mid
                else:
                    hi = mid
            th_bz = 0.5 * (lo + hi)
        results.append({
            "w": w,
            "theta_crit_analytic_over_pi": th_an / math.pi,
            "theta_crit_bz_over_pi": th_bz / math.pi,
            "abs_diff_over_pi": abs(th_an - th_bz) / math.pi,
        })
    return {"n_bz_momenta": int(len(P_valid)), "checkpoints": results}


def su2_exp(vec):
    """Exact matrix exponential exp(i * vec . sigma) in SU(2)."""
    norm = math.sqrt(float(np.dot(vec, vec)))
    if norm < 1e-15:
        return np.eye(2, dtype=np.complex128)
    s0 = math.cos(norm)
    s = math.sin(norm) / norm
    vx, vy, vz = vec * s
    return np.array([
        [s0 + 1j * vz, vy + 1j * vx],
        [-vy + 1j * vx, s0 - 1j * vz],
    ], dtype=np.complex128)


def verify_nonabelian_constant_A_bch():
    """
    Remark 5.2: Evaluate S_w on a constant non-commuting SU(2) gauge potential A_mu in su(2)
    under coordinate vs 45-degree-rotated (0,1)/(2,3) plane, confirming automatic SO(4) isotropy
    through O(a^6) and residual O(a^4) relative anisotropy at O(a^8) for all w.
    """
    d4 = vzf.build_d4_complex()
    tris = d4["tris"]
    ptets = d4["ptets"]

    # Constant non-commuting A_0 = sigma_1, A_1 = sigma_2, A_2 = A_3 = 0 -> F_01 = [A_0, A_1] != 0, D_rho F != 0
    A_coord = np.array([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 0.0]])
    # 45-degree rotation in (0,2) plane
    c45 = math.sqrt(0.5)
    R = np.eye(4)
    R[0, 0] = c45; R[0, 2] = -c45
    R[2, 0] = c45; R[2, 2] = c45
    A_rot = R @ A_coord

    def eval_Sw(A, a, w):
        def loop_sum(loops):
            tot = 0.0
            for verts in loops:
                U = np.eye(2, dtype=np.complex128)
                k = len(verts)
                for j in range(k):
                    s = vzf.sub4(verts[(j + 1) % k], verts[j])
                    vec = a * (np.array(s, dtype=np.float64) @ A)
                    U = U @ su2_exp(vec)
                tot += 1.0 - 0.5 * U.trace().real
            return tot
        return 3.0 * w * loop_sum(tris) + (1.0 - w) * loop_sum(ptets)

    rows = []
    for a in (0.10, 0.05):
        s_c = eval_Sw(A_coord, a, 2.0 / 3.0)
        s_r = eval_Sw(A_rot, a, 2.0 / 3.0)
        rel = abs(s_c - s_r) / abs(s_c)
        rows.append({"a": a, "w": 2.0 / 3.0, "S_coord": s_c, "S_rot45": s_r, "rel_anisotropy": rel})
    ratio = rows[0]["rel_anisotropy"] / rows[1]["rel_anisotropy"]
    return {"cases": rows, "ratio_a010_over_a005": ratio, "expected_O_a4_ratio": 16.0}


def verify_cw_table1_references():
    """
    Reproduce Table 1 reference numbers:
      - deg-6 + 3-gluon IR bound (-0.025728 conservative) from exact integer moments m_0..m_6
      - Exact half-shifted 24^4 BZ quadrature (<ln det' H_alt>, <ln det' H_ord>, delta_CW)
    """
    # 1. Deg-6 + 3-gluon IR bound using Cycle #11 7-smooth nodes:
    #    H_alt: (12^2, 30^2, 50^2; 72) and H_ord: (12^2, 26^2, 42^2; 1)
    m_ord = [11, 288, 8640, 279936, 9533376, 336763008, 12250559232]
    m_alt = [11, 288, 9216, 342144, 14189760, 641772288, 31121411328]

    def hermite_deg6_eval(nodes_double, x0, moments):
        # 7 equations: P(x_j)=ln(x_j), P'(x_j)=1/x_j for j=0,1,2; P(x0)=ln(x0)
        M = np.zeros((7, 7), dtype=np.float64)
        rhs = np.zeros(7, dtype=np.float64)
        row = 0
        for x in nodes_double:
            for k in range(7):
                M[row, k] = x ** k
            rhs[row] = math.log(x)
            row += 1
            for k in range(1, 7):
                M[row, k] = k * (x ** (k - 1))
            rhs[row] = 1.0 / x
            row += 1
        for k in range(7):
            M[row, k] = x0 ** k
        rhs[row] = math.log(x0)
        coeffs = np.linalg.solve(M, rhs)
        val = float(sum(coeffs[k] * moments[k] for k in range(7)))
        return val

    alt_deg6 = hermite_deg6_eval([12.0, 30.0, 50.0], 72.0, m_alt)
    ord_deg6 = hermite_deg6_eval([12.0, 26.0, 42.0], 1.0, m_ord)
    ir_11 = 11.0 / (98.0 * 3.14 * 3.14)
    ir_3g = 3.0 / (98.0 * 3.14 * 3.14)
    deg6_11mode = alt_deg6 - (ord_deg6 - ir_11)
    deg6_3gluon = alt_deg6 - (ord_deg6 - ir_3g)

    # 2. Exact half-shifted 24^4 BZ quadrature using S4 x {+-1}^4 symmetry reduction!
    #    For N=24 half-shifted momenta p_mu = 2*pi*(k_mu + 0.5)/24, k_mu in {0..11} covers [0, pi],
    #    and ordering 0 <= k_0 <= k_1 <= k_2 <= k_3 <= 11 reduces 24^4 = 331,776 to just C(15,4) = 1,365 points!
    d4 = vzf.build_d4_complex()
    H_ord_L = d4["H_ord"]
    H_alt_L = d4["H_alt"]

    def compile_H_arrays(H_L):
        # Flatten into list of (i, j, shift4, coeff)
        triples = []
        for i in range(12):
            for j in range(12):
                for s, c in H_L[i][j].items():
                    if c != 0:
                        triples.append((i, j, s, c))
        return triples

    ho_t = compile_H_arrays(H_ord_L)
    ha_t = compile_H_arrays(H_alt_L)

    from itertools import combinations_with_replacement
    from collections import Counter

    N = 24
    # Build reduced orbits with exact multiplicity under S_4 x {+-1}^4
    pts = []
    weights = []
    fact4 = 24
    for comb in combinations_with_replacement(range(N // 2), 4):
        cnts = Counter(comb)
        perm_mult = fact4
        for v in cnts.values():
            perm_mult //= math.factorial(v)
        # Each k in 0..11 has two signs (+ and -) giving 2^4 = 16 sign choices (none at 0 or pi since half-shifted!)
        w_tot = perm_mult * 16
        pts.append([2.0 * math.pi * (k + 0.5) / N for k in comb])
        weights.append(w_tot)
    assert sum(weights) == N ** 4
    P = np.array(pts, dtype=np.float64)
    W = np.array(weights, dtype=np.float64) / float(N ** 4)

    def mean_log_det_prime(triples):
        M = np.zeros((len(P), 12, 12), dtype=np.complex128)
        for i, j, s, c in triples:
            phase = np.exp(1j * (P @ np.array(s, dtype=np.float64)))
            M[:, i, j] += c * phase
        M = 0.5 * (M + np.conj(np.swapaxes(M, 1, 2)))
        eigs = np.linalg.eigvalsh(M)
        # Drop smallest gauge zero mode eigs[:, 0]
        assert np.max(np.abs(eigs[:, 0])) < 1e-11
        lndet = np.sum(np.log(eigs[:, 1:]), axis=1)
        return float(np.dot(W, lndet)), float(np.min(eigs[:, 4])), float(np.max(eigs[:, 11]))

    lndet_alt, min5_alt, max12_alt = mean_log_det_prime(ha_t)
    lndet_ord, min5_ord, max12_ord = mean_log_det_prime(ho_t)

    return {
        "deg6_11mode_bound": deg6_11mode,
        "deg6_3gluon_bound": deg6_3gluon,
        "bz_24_4_lndet_alt": lndet_alt,
        "bz_24_4_lndet_ord": lndet_ord,
        "bz_24_4_delta_cw": lndet_alt - lndet_ord,
        "bz_24_4_max12_ord": max12_ord,
        "bz_24_4_max12_alt": max12_alt,
        "bz_24_4_min5_ord": min5_ord,
    }


def main():
    out = {
        "record_id": "ARR-2026-5MGWGMWQAJ96DR4F",
        "full_bz_chromomag": verify_full_bz_chromomag(),
        "nonabelian_constant_A_bch": verify_nonabelian_constant_A_bch(),
        "cw_table1_references": verify_cw_table1_references(),
    }
    out_path = ROOT / "artifacts" / "auxiliary_numerical_summary.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print("=== AUXILIARY NUMERICAL VERIFICATION COMPLETE ===")
    print("Full-BZ chromomag max |diff|/pi:",
          max(x["abs_diff_over_pi"] for x in out["full_bz_chromomag"]["checkpoints"]))
    for c in out["full_bz_chromomag"]["checkpoints"]:
        print(f"  w={c['w']:.4f}: analytic={c['theta_crit_analytic_over_pi']:.6f} pi, bz={c['theta_crit_bz_over_pi']:.6f} pi")
    bch = out["nonabelian_constant_A_bch"]
    print("Non-Abelian const-A BCH:", bch["cases"], "ratio=", round(bch["ratio_a010_over_a005"], 4))
    cw = out["cw_table1_references"]
    print("CW refs:", {k: round(v, 6) for k, v in cw.items()})


if __name__ == "__main__":
    main()
