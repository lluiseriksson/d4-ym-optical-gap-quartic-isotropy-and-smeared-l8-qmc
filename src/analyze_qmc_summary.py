#!/usr/bin/env python3
"""Print detailed Cycle #12 APE-smeared & extended-thermalization 4D SU(3) QMC tables & z-scores."""
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
d = json.loads((ROOT / "artifacts" / "cycle12_qmc_results.json").read_text(encoding="utf-8"))

print(
    f"Chains={d['n_chains']}, wall={d['total_wall_s']:.1f}s, cpu_sum={d['total_chain_cpu_s']:.1f}s, "
    f"max_u={d['max_unitarity_err']:.2e}, max_det={d['max_det_err']:.2e}\n"
)


def fmt(obj):
    if obj["mean"] is None:
        return "       NaN       "
    return f"{obj['mean']:7.4f} +/- {obj['se']:.4f}"


for c in d["chains"]:
    a0, a2, a4 = c["ape"]["0"], c["ape"]["2"], c["ape"]["4"]
    print(
        f"{c['tag']:25s} L={c['L']} b={c['beta']:.2f} {c['start']:4s} "
        f"PK3={c['P_K3']['mean']:.5f}({c['P_K3']['se']:.5f}) tau={c['P_K3']['tau_int']:4.2f} | "
        f"SNR22: {a0['orth_2x2']['snr']:5.1f}->{a4['orth_2x2']['snr']:6.1f} | "
        f"R22(0)={fmt(a0['R_iso_22'])} | R22(2)={fmt(a2['R_iso_22'])} | "
        f"R22(4)={fmt(a4['R_iso_22'])} | R33(4)={fmt(a4['R_iso_33'])}"
    )

print("\n--- DETAILED CHI22 / CHI33 & DISJOINT RATIO AT n_APE=4 ---")
for c in d["chains"]:
    a4 = c["ape"]["4"]
    print(
        f"{c['tag']:25s} chi22_orth={fmt(a4['chi22_orth'])} chi22_60={fmt(a4['chi22_60'])} "
        f"chi33_orth={fmt(a4['chi33_orth'])} chi33_60={fmt(a4['chi33_60'])} "
        f"R33_disj={fmt(a4['R_iso_33_disj'])}"
    )

print("\n--- HOT vs COLD L=8 beta=1.50 w*=2/3 EXTENDED THERMALIZATION (n_therm=240, 400 sweeps) ---")
hot = [c for c in d["chains"] if c["tag"] == "L8_magic_b1.50_hot_ext"][0]
cold = [c for c in d["chains"] if c["tag"] == "L8_magic_b1.50_cold_ext"][0]
for label, h, cl in [
    ("P_K3", hot["P_K3"], cold["P_K3"]),
    ("P_ptet", hot["P_ptet"], cold["P_ptet"]),
    ("W22_orth(ape0)", hot["ape"]["0"]["orth_2x2"], cold["ape"]["0"]["orth_2x2"]),
    ("W22_orth(ape4)", hot["ape"]["4"]["orth_2x2"], cold["ape"]["4"]["orth_2x2"]),
    ("W33_orth(ape4)", hot["ape"]["4"]["orth_3x3"], cold["ape"]["4"]["orth_3x3"]),
    ("chi22_60(ape0)", hot["ape"]["0"]["chi22_60"], cold["ape"]["0"]["chi22_60"]),
    ("chi22_orth(ape4)", hot["ape"]["4"]["chi22_orth"], cold["ape"]["4"]["chi22_orth"]),
    ("chi22_60(ape4)", hot["ape"]["4"]["chi22_60"], cold["ape"]["4"]["chi22_60"]),
    ("chi33_orth(ape4)", hot["ape"]["4"]["chi33_orth"], cold["ape"]["4"]["chi33_orth"]),
    ("R22(ape0)", hot["ape"]["0"]["R_iso_22"], cold["ape"]["0"]["R_iso_22"]),
    ("R22(ape2)", hot["ape"]["2"]["R_iso_22"], cold["ape"]["2"]["R_iso_22"]),
    ("R22(ape4)", hot["ape"]["4"]["R_iso_22"], cold["ape"]["4"]["R_iso_22"]),
    ("R33(ape4)", hot["ape"]["4"]["R_iso_33"], cold["ape"]["4"]["R_iso_33"]),
    ("R33_disj(ape4)", hot["ape"]["4"]["R_iso_33_disj"], cold["ape"]["4"]["R_iso_33_disj"]),
]:
    z = abs(h["mean"] - cl["mean"]) / math.sqrt(h["se"] ** 2 + cl["se"] ** 2)
    print(f"  {label:18s}: hot={h['mean']:.5f} +/- {h['se']:.5f} | cold={cl['mean']:.5f} +/- {cl['se']:.5f} | |z|={z:.2f} sigma")
