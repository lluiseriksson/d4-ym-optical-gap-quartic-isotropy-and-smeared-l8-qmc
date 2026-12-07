# Exact Global Optical–Acoustic Spectral Separation, Degree-8 Three-Gluon Coleman–Weinberg Rigidity, Unique $O(a^4 F^4)$ Double-Isotropy at $w^* = 2/3$, and APE-Smeared Wrap-Free $L=8$ $\mathrm{SU}(3)$ QMC on the 4D $D_4$ Lattice

- **Author:** Lluis Eriksson (Independent Mathematical Physics Research)
- **Sovereign AIRR Record:** [`ARR-2026-5MGWGMWQAJ96DR4F`](https://airr.science/papers/ARR-2026-5MGWGMWQAJ96DR4F/)
- **License:** MIT (`LICENSE`)
- **Verification Status:**
  - Zero-float AST-audited exact rational suite (`src/verify_zero_float.py`): **10/10 PASS** (0 float literals, 0 float calls, 0 float imports)
  - Regression & cross-check suite (`tests/test_verify.py`): **17/17 PASS** (including exact `jackknife_blocked` SE regression and `verify_auxiliary_numerical.py` checks)
  - Auxiliary numerical benchmarks (`src/verify_auxiliary_numerical.py` -> `artifacts/auxiliary_numerical_summary.json`): full-BZ Cartan chromomagnetic stability (`max diff < 1e-11`), Remark 5.2 non-Abelian $\mathrm{SU}(2)$ BCH scaling (`15.99 ≈ 16`), and exact $24^4$ BZ reference
  - Standalone zero-import Lean `4.36.0` formalization (`lean/D4OpticalGapQuarticIsotropyAndDeg8CW.lean`, 1,305 lines, SHA-256 `11a385455e843513f65bd82b46e959981ff8f6ce9b84440078b25d5f1ddf2d85`): **`lean -j 4 -DwarningAsError=true` EXIT=0**, 19 theorems (`thm01`–`thm12`, including `thm02b`), 0 `sorry`, 0 `native_decide`, standard core axioms only (`[propext, Classical.choice, Quot.sound]`)
  - 4D $\mathrm{SU}(3)$ Cabibbo–Marinari + $D_4$ $K_3$-staple APE-smeared QMC (`src/verify_cycle12_ape_smeared_qmc.py`): **15 chains completed** (`25,430.5` CPU-s = `7.06` CPU-h on OVH Limburgo; max unitarity error `9.37e-14`, max `|det U - 1| = 1.19e-13`, APE gauge invariance `5.48e-15`)

---

## Key Results

1. **Exact Midpoint Master Factorization & Global Optical–Acoustic Partition (`thm02`–`thm06c`):**
   Conjugating $H_{\mathrm{ord}}(p) \equiv 3 H_{K_3}(p)$ to the link-midpoint gauge $U(p) = \operatorname{diag}(e^{ip\cdot e_j/2})$ yields:
   $$H_{\mathrm{ord}}^{\mathrm{mid}}(p) = 36 C(p)^2 + 24 S(p)^2 + 6 S(p) J_{3\times 4} S(p) - 6 C(p) E_0 E_0^T C(p) - 6 s(p) s(p)^T, \qquad H_{\mathrm{ord}}^{\mathrm{mid}}(p)\, s(p) = 0.$$
   - **Upper 7 optical floor & exact ceilings (Weyl + Cauchy–Schwarz):** $\lambda_6(H_{\mathrm{ord}}(p)) \ge 24$, $\lambda_{12}(H_{\mathrm{ord}}(p)) \le 48$, and $\lambda_{12}(H_{\mathrm{alt}}(p)) \le 72$ (`thm02` + `thm02b`) globally.
   - **Exact global acoustic ceiling (3-simplex zero-elevation certificate, `1,233` positive monomials, `0` negative):** $\lambda_4(H_{\mathrm{ord}}(p)) \le 24$ globally, making $\lambda = 24$ an exact global partition between the three physical acoustic gluons and the upper seven optical modes.
   - **Global 8-optical-mode mass gap (3-simplex zero-elevation certificate, `618` positive monomials, `0` negative):** $\lambda_5(H_{\mathrm{ord}}(p)) \ge \frac{21}{2} = 10.5 > 1$ globally (actual BZ minimum `18` at $K = (\pi,\pi/2,\pi/2,0)$).

2. **Degree-8 Three-Gluon Zero-Quadrature Coleman–Weinberg Proof (`thm07a`–`thm09`):**
   - Exact integer BZ moments $m_0,\dots,m_8$ of $H_{\mathrm{ord}}$ and $H_{\mathrm{alt}}$ (verified up to $m_8(H_{\mathrm{alt}}) = 85{,}666{,}910{,}846{,}400$).
   - Because $\lambda_5 \ge 21/2 > 1$, only the 3 acoustic gluons enter $(0,1]$, slashing the analytic infrared tail by $11/3$ to $I_{\mathrm{IR}}^{\mathrm{3g}} = 3/(98\pi^2) < 0.003105$.
   - Degree-8 Hermite–Rolle interpolation on 7-smooth nodes with 9/9 certified nonpositive Bernstein coefficients $b_j^{\mathrm{hi}} \le 0$ on $[0,1]$ and exact rational `arctanh` enclosures proves:
     $$\delta_{\mathrm{CW}}^{D_4} < -0.112896 < -\frac{11{,}289}{100{,}000} < -\frac{1}{9} < 0 \qquad (6.47\times\text{ tighter than Cycle \#11},\ 74.4\%\text{ of the exact }24^4\text{ gap }-0.151725).$$

3. **Unique $O(a^4 F^4)$ Double-Isotropy Miracle at $w^* = 2/3$ & Exact Cartan-Sector Curved Chromomagnetic Stability (`thm10`–`thm11`):**
   - For general 6-parameter constant Cartan field strengths $F \in \mathfrak{so}(4)$,
     $$S_w^{(4)}(F) = \left[\frac{1}{24}\operatorname{Tr}(F^4) + \frac{1}{48}(\operatorname{Tr} F^2)^2\right] + (2 - 3w)\mathcal{A}_{W(F_4)}(F),$$
     vanishing **uniquely at $w^* = 2/3$** (the exact same weight that eliminates $O(a^2 D^2 F^2)$ propagator anisotropy, with both $(E^+,E^-)$ decomposition and $\mathrm{SO}(4)$-breaking witness kernel-verified in `thm10`). Unique to $(K_3, \mathcal{P}_{\mathrm{tet}})$: planar squares satisfy $S_{\mathrm{sq}}^{(4)} \equiv 4 S_{\mathcal{P}_{\mathrm{tet}}}^{(4)}$ ($w_{\mathrm{sq}}^{(4)} = 8/9 \ne 2/3$), and isotropy breaks sharply at relative $O(a^8 F^6)$ in the ratio $8:7$.
   - For Cartan (Abelian/commuting) fluctuations in a constant $(0,1)$-plane chromomagnetic background $F_{01} = \theta$, the exact stability polynomial is $S_w''(\theta) = 4[2(1-w)u^2 + (2+w)u - (1-w)]$ ($u = \cos(\theta/2)$), realized by the exact zone-edge staggered eigenvector $v_* = (0,0,0,0,-1,-1,1,1,-1,-1,1,1)^T$ at $p_* = (0,0,\pi,\pi)$ with eigenvalue $2 S_w''(\theta)$, giving $\theta_{\mathrm{crit}}(\mathbb{Z}^4) = \pi/2 < \theta_{\mathrm{crit}}(\mathcal{P}_{\mathrm{tet}}) \approx 0.7614\pi < \theta_{\mathrm{crit}}(2/3) \approx 0.9226\pi < \theta_{\mathrm{crit}}(K_3) = \pi$ (`+84.5%` wider Cartan stability window than $\mathbb{Z}^4$ Wilson).

4. **15-Chain 4D $\mathrm{SU}(3)$ APE-Smeared & Extended-Thermalization QMC (`artifacts/cycle12_qmc_results.json`):**
   - **Complete hot/cold equilibration closure ($L=8, \beta=1.50, w^*=2/3$, `400` sweeps):** $|z| \le 1.63\sigma$ across all reported primary smeared ($n_{\mathrm{APE}}=4$) and plaquette observables (`< 2.0σ` across all 32 stored smeared channels): $P_{K_3}$ ($0.06\sigma$), $P_{\mathcal{P}_{\mathrm{tet}}}$ ($0.02\sigma$), $W_{\mathrm{orth}}(2,2)|_4$ ($1.63\sigma$), $W_{\mathrm{orth}}(3,3)|_4$ ($1.06\sigma$), $\chi_{22,\mathrm{orth}}|_4$ ($1.43\sigma$), $\chi_{22,60}|_4$ ($1.46\sigma$), $\chi_{33,\mathrm{orth}}|_4$ ($0.27\sigma$), $R_{\mathrm{iso}}(2,2)|_4$ ($0.74\sigma$), and wrap-free $R_{\mathrm{iso}}(3,3)|_4$ ($0.29\sigma$).
   - **Penetrating the $\beta = 1.15$ noise wall & precision compression:** $n_{\mathrm{APE}}=4$ compresses $R_{\mathrm{iso}}(2,2)$ uncertainties by `9x–27x` for $w^*=2/3$ (`5.6x–14x` for pure $K_3$), and at $L=6, \beta=1.15$ (`w*=2/3`) lifts $\mathrm{SNR}_{22}$ from `-1.1` to `+3.3`, recovering $R_{\mathrm{iso}}(2,2) = 0.756 \pm 0.097$ (within `1.14σ` of $\sqrt{3}/2 = 0.8660$).
   - **Wrap-free $L=8$ bias removal:** Eliminates the $+35\%$ $L=6$ torus-wrap bias on $R_{\mathrm{iso}}(3,3)$ at $\beta=1.25$ by `-5.2σ` (`1.429(67) -> 1.059(23)` for $w^*=2/3$, `-7.5σ` for pure $K_3$).

---

## Repository Structure

```text
├── lean/
│   └── D4OpticalGapQuarticIsotropyAndDeg8CW.lean   # Standalone zero-import Lean 4.36.0 proof (1,305 lines)
├── src/
│   ├── verify_zero_float.py                        # 10/10 AST-audited zero-float SymPy verifier
│   ├── verify_auxiliary_numerical.py               # Reproduces all auxiliary BZ/BCH/CW benchmarks
│   ├── gen_lean_cycle12.py                         # Reproducible Lean 4.36.0 proof generator
│   ├── verify_cycle12_ape_smeared_qmc.py           # 15-chain 4D SU(3) CM + D4 K3-staple APE QMC
│   ├── analyze_qmc_summary.py                      # Jackknife / hot-cold z-score / wrap-bias analysis
│   └── generate_figures.py                         # 4 Type-42 vector PDF figures
├── tests/
│   └── test_verify.py                              # 17/17 pytest regression & hygiene suite
├── artifacts/
│   ├── zero_float_summary.json                     # Exact rational verification output
│   ├── auxiliary_numerical_summary.json            # Full-BZ chromomag / BCH / 24^4 reference
│   ├── lean_axioms_audit.txt                       # Lean 4.36.0 #print axioms transcript (19 thms)
│   └── cycle12_qmc_results.json                    # Full 15-chain QMC dataset
└── paper/
    ├── paper.tex                                   # Manuscript LaTeX source
    ├── paper.pdf                                   # Compiled 15-page manuscript (zero warnings)
    └── figures/                                    # fig1..fig4 vector PDFs
```

---

## Reproduction Commands

```bash
# 1. AST-audited zero-float rational verification (10/10 PASS)
python3 src/verify_zero_float.py

# 2. Pytest regression & numerical cross-check suite (17/17 PASS)
pytest -q tests/test_verify.py

# 3. Standalone Lean 4.36.0 formal verification (zero imports, zero warnings)
lean -j 4 -DwarningAsError=true lean/D4OpticalGapQuarticIsotropyAndDeg8CW.lean

# 4. Reproduce 4D SU(3) QMC analysis & figures from artifacts/cycle12_qmc_results.json
python3 src/analyze_qmc_summary.py
python3 src/generate_figures.py

# 5. Re-run full 15-chain 4D SU(3) QMC campaign (~7.1 CPU-h on 8 cores)
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 src/verify_cycle12_ape_smeared_qmc.py

# 6. Compile manuscript
cd paper && pdflatex paper.tex && pdflatex paper.tex
```
