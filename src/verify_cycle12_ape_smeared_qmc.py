#!/usr/bin/env python3
"""
Cycle #12 (ARR-2026-5MGWGMWQAJ96DR4F) Large-Scale 4D SU(3) APE-Smeared & Extended-Thermalization QMC:
  - Exact W(F_4)-symmetric D_4 K_3-staple APE smearing (alpha_APE = 0.5, n_APE in {0, 2, 4})
    with exact gauge-covariant Cabibbo-Marinari polar SU(3) projection (verified gauge-invariant < 1e-13).
  - Suite A (L=6 Deep Confining Noise-Wall Breaking: 648 sites, 7,776 SU(3) links):
      8 chains: beta in {0.80, 1.00, 1.15, 1.25} x {w*=2/3 (magic), w=1 (pureK3)},
      n_therm=120, n_meas=200, meas_stride=2 (100 samples), measuring n_APE in {0, 2, 4}.
  - Suite B (L=8 Wrap-Free Extended-Thermalization Equilibration & Comparison: 2,048 sites, 24,576 links):
      7 chains:
        - beta=1.50 magic HOT + COLD (n_therm=240, n_meas=160, meas_stride=4 -> 400 sweeps, 40 samples)
        - beta=1.25, 1.90 magic HOT + beta=1.25, 1.50, 1.90 pureK3 HOT (n_therm=200/240, n_meas=160, meas_stride=4)
      measuring wrap-free 2x2 and 3x3 Creutz ratios and R_iso at n_APE in {0, 2, 4}.
"""
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
import numpy as np

POS_ROOTS = [
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]
ALL_ROOTS = POS_ROOTS + [tuple(-x for x in r) for r in POS_ROOTS]
ROOT_MAP = {r: (i, 1) for i, r in enumerate(POS_ROOTS)}
for _i, _r in enumerate(POS_ROOTS):
    ROOT_MAP[tuple(-x for x in _r)] = (_i, -1)

_LAT_CACHE = {}


def build_k3_and_ptet():
    rset = set(ALL_ROOTS)
    tris, tets = set(), set()
    for u in ALL_ROOTS:
        for v in ALL_ROOTS:
            if tuple(v[m] - u[m] for m in range(4)) in rset:
                verts = [(0, 0, 0, 0), u, v]
                mn = min(verts)
                tris.add(tuple(sorted(tuple(x[m] - mn[m] for m in range(4)) for x in verts)))
                for wv in ALL_ROOTS:
                    if tuple(wv[m] - u[m] for m in range(4)) in rset and tuple(wv[m] - v[m] for m in range(4)) in rset:
                        v4 = [(0, 0, 0, 0), u, v, wv]
                        mn4 = min(v4)
                        tets.add(tuple(sorted(tuple(x[m] - mn4[m] for m in range(4)) for x in v4)))
    assert len(tris) == 32 and len(tets) == 24
    ptets = []
    for (v0, v1, v2, v3) in sorted(tets):
        ptets.extend([(v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)])
    assert len(ptets) == 72
    return sorted(tris), ptets


def build_d4_torus(L):
    sites = [(x0, x1, x2, x3)
             for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
             if (x0 + x1 + x2 + x3) % 2 == 0]
    n_sites = len(sites)
    assert n_sites == (L ** 4) // 2
    site_id = {s: idx for idx, s in enumerate(sites)}
    n_links = n_sites * 12

    def link_id(x, d):
        return site_id[(x[0] % L, x[1] % L, x[2] % L, x[3] % L)] * 12 + d

    tris, ptets = build_k3_and_ptet()
    k3_idx = np.empty((n_sites * 32, 3), dtype=np.int32)
    k3_sgn = np.empty((n_sites * 32, 3), dtype=np.int8)
    k3_st_l = [[] for _ in range(n_links)]
    k3_st_s = [[] for _ in range(n_links)]
    row = 0
    for x in sites:
        for (v0, v1, v2) in tris:
            es = [(v0, v1), (v1, v2), (v2, v0)]
            lids, sgns = [], []
            for u, v in es:
                d_vec = tuple(v[m] - u[m] for m in range(4))
                di, sg = ROOT_MAP[d_vec]
                base = u if sg == 1 else v
                lid = link_id((x[0] + base[0], x[1] + base[1], x[2] + base[2], x[3] + base[3]), di)
                lids.append(lid)
                sgns.append(sg)
            k3_idx[row] = lids
            k3_sgn[row] = sgns
            row += 1
            for pos in range(3):
                l0, s0 = lids[pos], sgns[pos]
                if s0 == 1:
                    k3_st_l[l0].append([lids[(pos + 1) % 3], lids[(pos + 2) % 3]])
                    k3_st_s[l0].append([sgns[(pos + 1) % 3], sgns[(pos + 2) % 3]])
                else:
                    k3_st_l[l0].append([lids[(pos + 2) % 3], lids[(pos + 1) % 3]])
                    k3_st_s[l0].append([-sgns[(pos + 2) % 3], -sgns[(pos + 1) % 3]])

    pt_idx = np.empty((n_sites * 72, 4), dtype=np.int32)
    pt_sgn = np.empty((n_sites * 72, 4), dtype=np.int8)
    pt_st_l = [[] for _ in range(n_links)]
    pt_st_s = [[] for _ in range(n_links)]
    row = 0
    for x in sites:
        for (v0, v1, v2, v3) in ptets:
            es = [(v0, v1), (v1, v2), (v2, v3), (v3, v0)]
            lids, sgns = [], []
            for u, v in es:
                d_vec = tuple(v[m] - u[m] for m in range(4))
                di, sg = ROOT_MAP[d_vec]
                base = u if sg == 1 else v
                lid = link_id((x[0] + base[0], x[1] + base[1], x[2] + base[2], x[3] + base[3]), di)
                lids.append(lid)
                sgns.append(sg)
            pt_idx[row] = lids
            pt_sgn[row] = sgns
            row += 1
            for pos in range(4):
                l0, s0 = lids[pos], sgns[pos]
                if s0 == 1:
                    pt_st_l[l0].append([lids[(pos + 1) % 4], lids[(pos + 2) % 4], lids[(pos + 3) % 4]])
                    pt_st_s[l0].append([sgns[(pos + 1) % 4], sgns[(pos + 2) % 4], sgns[(pos + 3) % 4]])
                else:
                    pt_st_l[l0].append([lids[(pos + 3) % 4], lids[(pos + 2) % 4], lids[(pos + 1) % 4]])
                    pt_st_s[l0].append([-sgns[(pos + 3) % 4], -sgns[(pos + 2) % 4], -sgns[(pos + 1) % 4]])

    k3_st_l = np.array(k3_st_l, dtype=np.int32)
    k3_st_s = np.array(k3_st_s, dtype=np.int8)
    pt_st_l = np.array(pt_st_l, dtype=np.int32)
    pt_st_s = np.array(pt_st_s, dtype=np.int8)
    k3_st_ls = np.where(k3_st_s < 0, k3_st_l + n_links, k3_st_l)
    pt_st_ls = np.where(pt_st_s < 0, pt_st_l + n_links, pt_st_l)

    buckets = {}
    for x_idx, x in enumerate(sites):
        for d in range(12):
            key = (d, x[0] % 2, x[1] % 2, x[2] % 2)
            buckets.setdefault(key, []).append(x_idx * 12 + d)
    color_groups = []
    for llist in buckets.values():
        lset = set(llist)
        has_conflict = False
        for l in llist:
            if (set(k3_st_l[l].ravel()) & lset) or (set(pt_st_l[l].ravel()) & lset):
                has_conflict = True
                break
        if not has_conflict:
            color_groups.append(np.array(llist, dtype=np.int32))
        else:
            sub_cols = []
            for l in llist:
                nbrs = set(k3_st_l[l].ravel()) | set(pt_st_l[l].ravel())
                placed = False
                for sc_list, sc_set in sub_cols:
                    if not (nbrs & sc_set):
                        sc_list.append(l)
                        sc_set.add(l)
                        placed = True
                        break
                if not placed:
                    sub_cols.append(([l], {l}))
            for sc_list, _ in sub_cols:
                color_groups.append(np.array(sc_list, dtype=np.int32))
    for cg in color_groups:
        cset = set(int(x) for x in cg)
        assert not (cset & set(k3_st_l[cg].ravel().tolist()))
        assert not (cset & set(pt_st_l[cg].ravel().tolist()))

    orth_pairs, disj_pairs, cp_pairs, acute_pairs = [], [], [], []
    for i in range(12):
        for j in range(i + 1, 12):
            dot = sum(POS_ROOTS[i][m] * POS_ROOTS[j][m] for m in range(4))
            if dot == 0:
                orth_pairs.append((i, j, 1))
                s = tuple(POS_ROOTS[i][m] + POS_ROOTS[j][m] for m in range(4))
                if any(abs(x) == 2 for x in s):
                    cp_pairs.append((i, j, 1))
                else:
                    disj_pairs.append((i, j, 1))
            elif dot == 1:
                acute_pairs.append((i, j, 1))
            elif dot == -1:
                acute_pairs.append((i, j, -1))

    def build_loop_table(pairs, R, T):
        perim = 2 * (R + T)
        idx_arr = np.empty((n_sites * len(pairs), perim), dtype=np.int32)
        sgn_arr = np.empty((n_sites * len(pairs), perim), dtype=np.int8)
        row = 0
        for x in sites:
            for (di, dj, sj) in pairs:
                ei = POS_ROOTS[di]
                ej = tuple(sj * v for v in POS_ROOTS[dj])
                cur = list(x)
                pos = 0
                for _ in range(R):
                    idx_arr[row, pos] = link_id(cur, di)
                    sgn_arr[row, pos] = 1
                    for m in range(4):
                        cur[m] += ei[m]
                    pos += 1
                for _ in range(T):
                    if sj == 1:
                        idx_arr[row, pos] = link_id(cur, dj)
                        sgn_arr[row, pos] = 1
                    else:
                        nxt = [cur[m] + ej[m] for m in range(4)]
                        idx_arr[row, pos] = link_id(nxt, dj)
                        sgn_arr[row, pos] = -1
                    for m in range(4):
                        cur[m] += ej[m]
                    pos += 1
                for _ in range(R):
                    for m in range(4):
                        cur[m] -= ei[m]
                    idx_arr[row, pos] = link_id(cur, di)
                    sgn_arr[row, pos] = -1
                    pos += 1
                for _ in range(T):
                    if sj == 1:
                        for m in range(4):
                            cur[m] -= ej[m]
                        idx_arr[row, pos] = link_id(cur, dj)
                        sgn_arr[row, pos] = -1
                    else:
                        idx_arr[row, pos] = link_id(cur, dj)
                        sgn_arr[row, pos] = 1
                        for m in range(4):
                            cur[m] -= ej[m]
                    pos += 1
                row += 1
        return np.where(sgn_arr < 0, idx_arr + n_links, idx_arr)

    shapes = [("1x1", 1, 1), ("1x2", 1, 2), ("2x2", 2, 2), ("2x3", 2, 3), ("3x3", 3, 3)]
    return {
        "L": L, "n_sites": n_sites, "n_links": n_links,
        "k3_ls": np.where(k3_sgn < 0, k3_idx + n_links, k3_idx),
        "pt_ls": np.where(pt_sgn < 0, pt_idx + n_links, pt_idx),
        "k3_st_ls": k3_st_ls, "pt_st_ls": pt_st_ls,
        "color_groups": color_groups,
        "wilson_orth": {k: build_loop_table(orth_pairs, R, T) for (k, R, T) in shapes},
        "wilson_disj": {k: build_loop_table(disj_pairs, R, T) for (k, R, T) in shapes},
        "wilson_cp": {k: build_loop_table(cp_pairs, R, T) for (k, R, T) in shapes},
        "wilson_60": {k: build_loop_table(acute_pairs, R, T) for (k, R, T) in shapes},
    }


def reunitarize_su3(U):
    v0 = U[:, :, 0]
    v0 = v0 / np.linalg.norm(v0, axis=1, keepdims=True)
    v1 = U[:, :, 1] - np.sum(v0.conj() * U[:, :, 1], axis=1, keepdims=True) * v0
    v1 = v1 / np.linalg.norm(v1, axis=1, keepdims=True)
    v2 = np.cross(v0, v1).conj()
    return np.stack([v0, v1, v2], axis=2)


def haar_su3(rng, n):
    return reunitarize_su3(rng.normal(size=(n, 3, 3)) + 1j * rng.normal(size=(n, 3, 3)))


def _su2_quat_from_2x2(w00, w01, w10, w11):
    v0 = np.real(w00 + w11)
    v1 = -np.imag(w01 + w10)
    v2 = np.real(w10 - w01)
    v3 = -np.imag(w00 - w11)
    k = np.sqrt(v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
    sk = np.where(k > 1e-12, k, 1.0)
    return (k, np.where(k > 1e-12, v0 / sk, 1.0), np.where(k > 1e-12, v1 / sk, 0.0),
            np.where(k > 1e-12, v2 / sk, 0.0), np.where(k > 1e-12, v3 / sk, 0.0))


def _apply_su2_left(U_cur, p, q, r0, r1, r2, r3):
    R00 = r0 + 1j * r3
    R01 = r2 + 1j * r1
    R10 = -r2 + 1j * r1
    R11 = r0 - 1j * r3
    rp = U_cur[:, p, :].copy()
    rq = U_cur[:, q, :].copy()
    U_cur[:, p, :] = R00[:, None] * rp + R01[:, None] * rq
    U_cur[:, q, :] = R10[:, None] * rp + R11[:, None] * rq


def _kp_sample_x0(rng, alpha):
    n = len(alpha)
    x0 = np.empty(n, dtype=np.float64)
    todo = np.arange(n)
    small = alpha < 1e-8
    if np.any(small):
        rem = np.where(small)[0]
        while len(rem) > 0:
            u = rng.uniform(-1.0, 1.0, size=len(rem))
            v = rng.uniform(0.0, 1.0, size=len(rem))
            acc = (v * v) <= (1.0 - u * u)
            x0[rem[acc]] = u[acc]
            rem = rem[~acc]
        todo = np.where(~small)[0]
    while len(todo) > 0:
        a = alpha[todo]
        m = len(todo)
        r1 = np.maximum(rng.uniform(size=m), 1e-15)
        r2 = rng.uniform(size=m)
        r3 = np.maximum(rng.uniform(size=m), 1e-15)
        r4 = rng.uniform(size=m)
        c = np.cos(2.0 * math.pi * r2)
        y = -(np.log(r1) + c * c * np.log(r3)) / a
        acc = (y <= 2.0) & (r4 * r4 <= 1.0 - 0.5 * y)
        if np.any(acc):
            x0[todo[acc]] = 1.0 - y[acc]
            todo = todo[~acc]
    return x0


def compute_staple_sum_fast(U_both, cg, lat, w_k3):
    alpha = 3.0 * w_k3
    beta_p = 1.0 - w_k3
    S = None
    if alpha != 0.0:
        lk = lat["k3_st_ls"][cg]
        S = alpha * np.sum(U_both[lk[:, :, 0]] @ U_both[lk[:, :, 1]], axis=1)
    if beta_p != 0.0:
        lp = lat["pt_st_ls"][cg]
        Sp = beta_p * np.sum((U_both[lp[:, :, 0]] @ U_both[lp[:, :, 1]]) @ U_both[lp[:, :, 2]], axis=1)
        S = Sp if S is None else (S + Sp)
    return S


def cm_hb_sweep(U, U_both, lat, beta, w_k3, rng):
    n_links = lat["n_links"]
    for cg in lat["color_groups"]:
        S = compute_staple_sum_fast(U_both, cg, lat, w_k3)
        U_cur = U_both[cg].copy()
        n = len(cg)
        for (p, q) in ((0, 1), (0, 2), (1, 2)):
            w00 = np.sum(U_cur[:, p, :] * S[:, :, p], axis=1)
            w01 = np.sum(U_cur[:, p, :] * S[:, :, q], axis=1)
            w10 = np.sum(U_cur[:, q, :] * S[:, :, p], axis=1)
            w11 = np.sum(U_cur[:, q, :] * S[:, :, q], axis=1)
            k, v0, v1, v2, v3 = _su2_quat_from_2x2(w00, w01, w10, w11)
            alpha = (beta / 3.0) * k
            x0 = _kp_sample_x0(rng, alpha)
            rad = np.sqrt(np.maximum(0.0, 1.0 - x0 * x0))
            cos_th = rng.uniform(-1.0, 1.0, size=n)
            sin_th = np.sqrt(np.maximum(0.0, 1.0 - cos_th * cos_th))
            phi = rng.uniform(0.0, 2.0 * math.pi, size=n)
            x1 = rad * sin_th * np.cos(phi)
            x2 = rad * sin_th * np.sin(phi)
            x3 = rad * cos_th
            r0 = x0 * v0 - (x1 * v1 + x2 * v2 + x3 * v3)
            r1 = x0 * v1 + v0 * x1 - (x2 * v3 - x3 * v2)
            r2 = x0 * v2 + v0 * x2 - (x3 * v1 - x1 * v3)
            r3 = x0 * v3 + v0 * x3 - (x1 * v2 - x2 * v1)
            _apply_su2_left(U_cur, p, q, r0, r1, r2, r3)
        U[cg] = U_cur
        U_both[cg] = U_cur
        U_both[cg + n_links] = np.conj(np.swapaxes(U_cur, 1, 2))


def cm_or_sweep(U, U_both, lat, w_k3):
    n_links = lat["n_links"]
    for cg in lat["color_groups"]:
        S = compute_staple_sum_fast(U_both, cg, lat, w_k3)
        U_cur = U_both[cg].copy()
        for (p, q) in ((0, 1), (0, 2), (1, 2)):
            w00 = np.sum(U_cur[:, p, :] * S[:, :, p], axis=1)
            w01 = np.sum(U_cur[:, p, :] * S[:, :, q], axis=1)
            w10 = np.sum(U_cur[:, q, :] * S[:, :, p], axis=1)
            w11 = np.sum(U_cur[:, q, :] * S[:, :, q], axis=1)
            _, v0, v1, v2, v3 = _su2_quat_from_2x2(w00, w01, w10, w11)
            two = 2.0 * v0
            _apply_su2_left(U_cur, p, q, 2.0 * v0 * v0 - 1.0, two * v1, two * v2, two * v3)
        U[cg] = U_cur
        U_both[cg] = U_cur
        U_both[cg + n_links] = np.conj(np.swapaxes(U_cur, 1, 2))


def measure_plaquettes(U_both, lat):
    kl = lat["k3_ls"]
    Pk3 = U_both[kl[:, 0]] @ U_both[kl[:, 1]] @ U_both[kl[:, 2]]
    pk3 = float(np.mean(np.real(Pk3[:, 0, 0] + Pk3[:, 1, 1] + Pk3[:, 2, 2])) / 3.0)
    pl = lat["pt_ls"]
    Ppt = (U_both[pl[:, 0]] @ U_both[pl[:, 1]]) @ (U_both[pl[:, 2]] @ U_both[pl[:, 3]])
    ppt = float(np.mean(np.real(Ppt[:, 0, 0] + Ppt[:, 1, 1] + Ppt[:, 2, 2])) / 3.0)
    return pk3, ppt


def polar_project_su3(W, U_init, n_iter=15):
    """Exact gauge-covariant polar SU(3) projection maximizing Re Tr(V W^dag).
    Strictly left- and right-gauge covariant: W -> g_x W g_y^dag => V -> g_x V g_y^dag.
    Initialized via exact U(3) SVD polar factor scaled to det=1, then refined by
    exact 3-subgroup SU(2) maximization of Re Tr(V W^dag) to machine precision.
    """
    u, _, vh = np.linalg.svd(W)
    V = u @ vh
    det_v = np.linalg.det(V)
    # Remove global U(1) phase (principal cube root -> gauge covariant since det(g_x W g_y^dag) = det(W)!)
    ang = np.angle(det_v) / 3.0
    V = V * np.exp(-1j * ang)[:, None, None]
    Wdag = np.conj(np.swapaxes(W, 1, 2))
    for _ in range(n_iter):
        for (p, q) in ((0, 1), (0, 2), (1, 2)):
            m00 = np.sum(V[:, p, :] * Wdag[:, :, p], axis=1)
            m01 = np.sum(V[:, p, :] * Wdag[:, :, q], axis=1)
            m10 = np.sum(V[:, q, :] * Wdag[:, :, p], axis=1)
            m11 = np.sum(V[:, q, :] * Wdag[:, :, q], axis=1)
            _, a0, a1, a2, a3 = _su2_quat_from_2x2(m00, m01, m10, m11)
            _apply_su2_left(V, p, q, a0, a1, a2, a3)
    return reunitarize_su3(V)


def ape_smear_d4_step(U, lat, alpha=0.5):
    """One W(F_4)-symmetric D_4 K_3-staple APE smearing step."""
    n_links = lat["n_links"]
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.conj(np.swapaxes(U, 1, 2))
    lk = lat["k3_st_ls"]
    S_rev = np.sum(U_both[lk[:, :, 0]] @ U_both[lk[:, :, 1]], axis=1)
    S_fwd = np.conj(np.swapaxes(S_rev, 1, 2))
    W = (1.0 - alpha) * U + (alpha / 8.0) * S_fwd
    return polar_project_su3(W, U, n_iter=12)


def measure_wilson_all(U, lat):
    n_links = lat["n_links"]
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.conj(np.swapaxes(U, 1, 2))

    def loop_mean(tbl):
        P = U_both[tbl[:, 0]]
        for col in range(1, tbl.shape[1]):
            P = P @ U_both[tbl[:, col]]
        return float(np.mean(np.real(P[:, 0, 0] + P[:, 1, 1] + P[:, 2, 2])) / 3.0)

    out = {}
    for fam, key in [("orth", "wilson_orth"), ("disj", "wilson_disj"), ("cp", "wilson_cp"), ("60", "wilson_60")]:
        for sh in ("1x1", "1x2", "2x2", "2x3", "3x3"):
            out[f"{fam}_{sh}"] = loop_mean(lat[key][sh])
    return out


def verify_ape_gauge_invariance():
    """Pre-flight unit test: verify exact SU(3) gauge invariance of APE-smeared Wilson loops (< 1e-12)."""
    lat = build_d4_torus(4)
    rng = np.random.default_rng(12345)
    U = haar_su3(rng, lat["n_links"])
    L = 4
    sites = [(x0, x1, x2, x3) for x0 in range(L) for x1 in range(L) for x2 in range(L) for x3 in range(L)
             if (x0 + x1 + x2 + x3) % 2 == 0]
    site_id = {s: idx for idx, s in enumerate(sites)}
    g = haar_su3(rng, len(sites))
    U_gt = np.empty_like(U)
    for x_idx, x in enumerate(sites):
        for di, r in enumerate(POS_ROOTS):
            y = ((x[0] + r[0]) % L, (x[1] + r[1]) % L, (x[2] + r[2]) % L, (x[3] + r[3]) % L)
            lid = x_idx * 12 + di
            U_gt[lid] = g[x_idx] @ U[lid] @ g[site_id[y]].conj().T

    U_s, U_gt_s = U.copy(), U_gt.copy()
    max_err = 0.0
    for _ in range(4):
        U_s = ape_smear_d4_step(U_s, lat, alpha=0.5)
        U_gt_s = ape_smear_d4_step(U_gt_s, lat, alpha=0.5)
        m1 = measure_wilson_all(U_s, lat)
        m2 = measure_wilson_all(U_gt_s, lat)
        for k in m1:
            max_err = max(max_err, abs(m1[k] - m2[k]))
    assert max_err < 1e-12, f"APE gauge invariance FAILED: {max_err}"
    # Also pre-flight heatbath positive-beta sign check on L=4, beta=2.0, w=2/3 (20 sweeps from hot -> P_K3 > 0.55)
    U_hb = haar_su3(rng, lat["n_links"])
    Ub_hb = np.empty((2 * lat["n_links"], 3, 3), dtype=np.complex128)
    Ub_hb[:lat["n_links"]] = U_hb
    Ub_hb[lat["n_links"]:] = np.conj(np.swapaxes(U_hb, 1, 2))
    for _ in range(20):
        cm_hb_sweep(U_hb, Ub_hb, lat, 2.0, 2.0 / 3.0, rng)
        cm_or_sweep(U_hb, Ub_hb, lat, 2.0 / 3.0)
    pk3_chk, ppt_chk = measure_plaquettes(Ub_hb, lat)
    assert pk3_chk > 0.55 and ppt_chk > 0.45, f"Heatbath sign check FAILED: P_K3={pk3_chk}, P_pt={ppt_chk}"
    print(f"PREFLIGHT PASS: APE gauge invariance max_err={max_err:.2e}; HB L=4 beta=2.0 P_K3={pk3_chk:.4f}, P_pt={ppt_chk:.4f}", flush=True)


def madras_sokal_tau_int(x):
    x = np.asarray(x, dtype=np.float64)
    n = len(x)
    if n < 8:
        return 0.5
    xm = x - np.mean(x)
    var = float(np.dot(xm, xm) / n)
    if var < 1e-15:
        return 0.5
    tau = 0.5
    for lag in range(1, n // 2):
        rho = float(np.dot(xm[:-lag], xm[lag:]) / (n * var))
        if rho <= 0.0:
            break
        tau += rho
        if lag >= 6.0 * tau:
            break
    return float(tau)


def jackknife_blocked(arr, n_blocks=10):
    arr = np.asarray(arr, dtype=np.float64)
    n = len(arr)
    bs = max(1, n // n_blocks)
    nb = n // bs
    if nb < 2:
        return float(np.mean(arr)), float(np.std(arr, ddof=1) / math.sqrt(max(1, n)))
    blocks = np.array([np.mean(arr[i * bs:(i + 1) * bs]) for i in range(nb)])
    mean = float(np.mean(blocks))
    jks = np.array([(np.sum(blocks) - blocks[i]) / (nb - 1) for i in range(nb)])
    jk_mean = float(np.mean(jks))
    se = float(math.sqrt((nb - 1) / nb * np.sum((jks - jk_mean) ** 2)))
    return mean, se


def jackknife_creutz(w_rr, w_r1r1, w_rr1, n_blocks=10):
    w_rr = np.asarray(w_rr, dtype=np.float64)
    w_r1r1 = np.asarray(w_r1r1, dtype=np.float64)
    w_rr1 = np.asarray(w_rr1, dtype=np.float64)
    n = len(w_rr)
    bs = max(1, n // n_blocks)
    nb = n // bs
    b_rr = np.array([np.mean(w_rr[i * bs:(i + 1) * bs]) for i in range(nb)])
    b_11 = np.array([np.mean(w_r1r1[i * bs:(i + 1) * bs]) for i in range(nb)])
    b_r1 = np.array([np.mean(w_rr1[i * bs:(i + 1) * bs]) for i in range(nb)])

    def chi_fn(a, b, c):
        if a <= 0 or b <= 0 or c <= 0:
            return float("nan")
        return -math.log((a * b) / (c * c))

    full = chi_fn(float(np.mean(b_rr)), float(np.mean(b_11)), float(np.mean(b_r1)))
    jks = []
    for i in range(nb):
        a = (np.sum(b_rr) - b_rr[i]) / (nb - 1)
        b = (np.sum(b_11) - b_11[i]) / (nb - 1)
        c = (np.sum(b_r1) - b_r1[i]) / (nb - 1)
        jks.append(chi_fn(a, b, c))
    jks = np.array(jks, dtype=np.float64)
    if np.any(np.isnan(jks)) or math.isnan(full):
        return None, None
    jk_mean = float(np.mean(jks))
    se = float(math.sqrt((nb - 1) / nb * np.sum((jks - jk_mean) ** 2)))
    return full, se


def jackknife_ratio_creutz(o_rr, o_11, o_r1, a_rr, a_11, a_r1, n_blocks=10):
    arrs = [np.asarray(x, dtype=np.float64) for x in (o_rr, o_11, o_r1, a_rr, a_11, a_r1)]
    n = len(arrs[0])
    bs = max(1, n // n_blocks)
    nb = n // bs
    bs_arrs = [np.array([np.mean(x[i * bs:(i + 1) * bs]) for i in range(nb)]) for x in arrs]

    def r_fn(vals):
        o1, o2, o3, a1, a2, a3 = vals
        if min(o1, o2, o3, a1, a2, a3) <= 0:
            return float("nan")
        co = -math.log((o1 * o2) / (o3 * o3))
        ca = -math.log((a1 * a2) / (a3 * a3))
        if abs(co) < 1e-12:
            return float("nan")
        return ca / co

    full = r_fn([float(np.mean(b)) for b in bs_arrs])
    jks = []
    for i in range(nb):
        v = [(np.sum(b) - b[i]) / (nb - 1) for b in bs_arrs]
        jks.append(r_fn(v))
    jks = np.array(jks, dtype=np.float64)
    if np.any(np.isnan(jks)) or math.isnan(full):
        return None, None
    jk_mean = float(np.mean(jks))
    se = float(math.sqrt((nb - 1) / nb * np.sum((jks - jk_mean) ** 2)))
    return full, se


def _run_chain(job):
    t0 = time.time()
    L = job["L"]
    if L not in _LAT_CACHE:
        _LAT_CACHE[L] = build_d4_torus(L)
    lat = _LAT_CACHE[L]
    n_links = lat["n_links"]
    rng = np.random.default_rng(job["seed"])
    if job["start"] == "hot":
        U = haar_su3(rng, n_links)
    else:
        U = np.broadcast_to(np.eye(3, dtype=np.complex128), (n_links, 3, 3)).copy()
    U_both = np.empty((2 * n_links, 3, 3), dtype=np.complex128)
    U_both[:n_links] = U
    U_both[n_links:] = np.conj(np.swapaxes(U, 1, 2))

    beta = job["beta"]
    w_k3 = job["w_k3"]
    n_therm = job["n_therm"]
    n_meas = job["n_meas"]
    stride = job["meas_stride"]
    n_or = job["n_or"]
    ape_levels = (0, 2, 4)

    def one_sweep():
        cm_hb_sweep(U, U_both, lat, beta, w_k3, rng)
        for _ in range(n_or):
            cm_or_sweep(U, U_both, lat, w_k3)

    therm_trace = []
    for sw in range(1, n_therm + 1):
        one_sweep()
        if sw % 20 == 0 or sw == n_therm:
            pk3, ppt = measure_plaquettes(U_both, lat)
            therm_trace.append({"sweep": sw, "P_K3": pk3, "P_ptet": ppt})

    pk3_ts, ppt_ts = [], []
    w_ts = {lv: {} for lv in ape_levels}
    for sw in range(1, n_meas + 1):
        one_sweep()
        pk3, ppt = measure_plaquettes(U_both, lat)
        pk3_ts.append(pk3)
        ppt_ts.append(ppt)
        if sw % stride == 0:
            U_cur = U
            for step in range(0, 5):
                if step > 0:
                    U_cur = ape_smear_d4_step(U_cur, lat, alpha=0.5)
                if step in ape_levels:
                    m = measure_wilson_all(U_cur, lat)
                    for k, val in m.items():
                        w_ts[step].setdefault(k, []).append(val)

    UUd = U @ np.conj(np.swapaxes(U, 1, 2))
    max_u_err = float(np.max(np.abs(UUd - np.eye(3))))
    max_det_err = float(np.max(np.abs(np.linalg.det(U) - 1.0)))

    pk3_m, pk3_se = jackknife_blocked(pk3_ts)
    ppt_m, ppt_se = jackknife_blocked(ppt_ts)
    tau_pk3 = madras_sokal_tau_int(pk3_ts)
    tau_ppt = madras_sokal_tau_int(ppt_ts)

    ape_summary = {}
    for lv in ape_levels:
        d = w_ts[lv]
        s = {}
        for k, vals in d.items():
            m, se = jackknife_blocked(vals)
            s[k] = {"mean": m, "se": se, "snr": (m / se if se > 0 else 0.0)}
        for fam in ("orth", "disj", "cp", "60"):
            c2, c2e = jackknife_creutz(d[f"{fam}_2x2"], d[f"{fam}_1x1"], d[f"{fam}_1x2"])
            c3, c3e = jackknife_creutz(d[f"{fam}_3x3"], d[f"{fam}_2x2"], d[f"{fam}_2x3"])
            s[f"chi22_{fam}"] = {"mean": c2, "se": c2e}
            s[f"chi33_{fam}"] = {"mean": c3, "se": c3e}
        r2, r2e = jackknife_ratio_creutz(d["orth_2x2"], d["orth_1x1"], d["orth_1x2"],
                                         d["60_2x2"], d["60_1x1"], d["60_1x2"])
        r3, r3e = jackknife_ratio_creutz(d["orth_3x3"], d["orth_2x2"], d["orth_2x3"],
                                         d["60_3x3"], d["60_2x2"], d["60_2x3"])
        r2d, r2de = jackknife_ratio_creutz(d["disj_2x2"], d["disj_1x1"], d["disj_1x2"],
                                           d["60_2x2"], d["60_1x1"], d["60_1x2"])
        r3d, r3de = jackknife_ratio_creutz(d["disj_3x3"], d["disj_2x2"], d["disj_2x3"],
                                           d["60_3x3"], d["60_2x2"], d["60_2x3"])
        s["R_iso_22"] = {"mean": r2, "se": r2e}
        s["R_iso_33"] = {"mean": r3, "se": r3e}
        s["R_iso_22_disj"] = {"mean": r2d, "se": r2de}
        s["R_iso_33_disj"] = {"mean": r3d, "se": r3de}
        s["tau_w22_orth"] = madras_sokal_tau_int(d["orth_2x2"])
        s["tau_w33_orth"] = madras_sokal_tau_int(d["orth_3x3"])
        ape_summary[str(lv)] = s

    wall = time.time() - t0
    res = {
        "tag": job["tag"], "suite": job["suite"], "L": L, "w_k3": w_k3, "beta": beta,
        "start": job["start"], "n_therm": n_therm, "n_meas": n_meas, "meas_stride": stride,
        "n_samples": len(w_ts[0]["orth_1x1"]), "n_or": n_or, "seed": job["seed"],
        "wall_s": wall, "max_unitarity_err": max_u_err, "max_det_err": max_det_err,
        "P_K3": {"mean": pk3_m, "se": pk3_se, "tau_int": tau_pk3},
        "P_ptet": {"mean": ppt_m, "se": ppt_se, "tau_int": tau_ppt},
        "therm_trace": therm_trace,
        "ape": ape_summary,
    }
    os.makedirs("artifacts/chains", exist_ok=True)
    with open(f"artifacts/chains/{job['tag']}.json", "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2)
    r2_0 = ape_summary["0"]["R_iso_22"]["mean"]
    r2_4 = ape_summary["4"]["R_iso_22"]["mean"]
    r3_4 = ape_summary["4"]["R_iso_33"]["mean"]
    f0 = f"{r2_0:.4f}" if r2_0 is not None else "NaN"
    f4 = f"{r2_4:.4f}" if r2_4 is not None else "NaN"
    g4 = f"{r3_4:.4f}" if r3_4 is not None else "NaN"
    print(f"DONE {job['tag']:26s} ({wall:5.1f}s) P_K3={pk3_m:.5f}+/-{pk3_se:.5f} "
          f"R22(ape0)={f0:>7s} R22(ape4)={f4:>7s} R33(ape4)={g4:>7s}", flush=True)
    return res


def main():
    verify_ape_gauge_invariance()
    jobs = []
    # Suite A: L=6 deep confining noise-wall breaking (8 chains)
    seed = 12000
    for w_k3, w_lbl in [(2.0 / 3.0, "magic"), (1.0, "pureK3")]:
        for beta in [0.80, 1.00, 1.15, 1.25]:
            seed += 1
            jobs.append({
                "tag": f"L6_{w_lbl}_b{beta:.2f}_ape",
                "suite": "l6_ape_confining",
                "L": 6, "w_k3": w_k3, "beta": beta, "start": "hot",
                "n_therm": 120, "n_meas": 200, "meas_stride": 2, "n_or": 2, "seed": seed,
            })
    # Suite B: L=8 wrap-free extended thermalization & hot/cold closure (7 chains; stride=4 -> 40 independent samples)
    seed = 12100
    jobs.append({
        "tag": "L8_magic_b1.50_hot_ext", "suite": "l8_ext_equil",
        "L": 8, "w_k3": 2.0 / 3.0, "beta": 1.50, "start": "hot",
        "n_therm": 240, "n_meas": 160, "meas_stride": 4, "n_or": 2, "seed": seed + 1,
    })
    jobs.append({
        "tag": "L8_magic_b1.50_cold_ext", "suite": "l8_ext_equil",
        "L": 8, "w_k3": 2.0 / 3.0, "beta": 1.50, "start": "cold",
        "n_therm": 240, "n_meas": 160, "meas_stride": 4, "n_or": 2, "seed": seed + 2,
    })
    for w_k3, w_lbl in [(2.0 / 3.0, "magic"), (1.0, "pureK3")]:
        for beta in [1.25, 1.90]:
            seed += 10
            jobs.append({
                "tag": f"L8_{w_lbl}_b{beta:.2f}_ape", "suite": "l8_wrapfree_ape",
                "L": 8, "w_k3": w_k3, "beta": beta, "start": "hot",
                "n_therm": 200, "n_meas": 160, "meas_stride": 4, "n_or": 2, "seed": seed,
            })
    jobs.append({
        "tag": "L8_pureK3_b1.50_ape", "suite": "l8_wrapfree_ape",
        "L": 8, "w_k3": 1.0, "beta": 1.50, "start": "hot",
        "n_therm": 240, "n_meas": 160, "meas_stride": 4, "n_or": 2, "seed": 12199,
    })

    cached, to_run = {}, []
    for job in jobs:
        cp = f"artifacts/chains/{job['tag']}.json"
        if os.path.exists(cp):
            with open(cp, encoding="utf-8") as cf:
                cached[job["tag"]] = json.load(cf)
            print(f"CACHED {job['tag']}", flush=True)
        else:
            to_run.append(job)

    n_workers = min(8, max(1, len(to_run)))
    print(f"Launching {len(to_run)} chains ({len(cached)} cached) on {n_workers} workers...", flush=True)
    t0 = time.time()
    fresh = {}
    if to_run:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for r in ex.map(_run_chain, to_run):
                fresh[r["tag"]] = r
    results = [cached[j["tag"]] if j["tag"] in cached else fresh[j["tag"]] for j in jobs]
    wall_total = time.time() - t0
    summary = {
        "record_id": "ARR-2026-5MGWGMWQAJ96DR4F",
        "n_chains": len(results),
        "total_wall_s": wall_total,
        "total_chain_cpu_s": float(sum(r["wall_s"] for r in results)),
        "max_unitarity_err": max(r["max_unitarity_err"] for r in results),
        "max_det_err": max(r["max_det_err"] for r in results),
        "target_so4_area_ratio_sqrt3_over_2": math.sqrt(3.0) / 2.0,
        "chains": results,
    }
    os.makedirs("artifacts", exist_ok=True)
    with open("artifacts/cycle12_qmc_results.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"ALL {len(results)} CHAINS COMPLETED in {wall_total:.1f}s (CPU sum {summary['total_chain_cpu_s']:.1f}s)!", flush=True)


if __name__ == "__main__":
    main()
