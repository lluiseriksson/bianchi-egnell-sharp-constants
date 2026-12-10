# Explicit Two-Sided Constants, Exact Multi-Bubble Axis Reduction, and All-Dimension Stability Bounds for the Bianchi–Egnell Inequality and Its Gaussian Log-Sobolev Limit

[![CI](https://github.com/lluiseriksson/bianchi-egnell-sharp-constants/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/bianchi-egnell-sharp-constants/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Companion verification repository for **`ARR-2026-3M4RTA1X5W8MQVZ7`** (published on [airr.science](https://airr.science/papers/ARR-2026-3M4RTA1X5W8MQVZ7/)).

## Main Certified Results

- **Harmonic-Mean Sign-Changing Reduction (Theorem 1.1(b)):**
  $$c_{\mathrm{BE}}(d) \ge \left(\frac{1}{c_{\mathrm{BE}}^+(d)} + \frac{1}{2 - 2^{1-2/d}}\right)^{-1} \qquad (\forall\, d \ge 3).$$
- **Low-Dimension Explicit Lower Bounds (Theorem 1.2(a), Claim `C02`):**
  $c_{\mathrm{BE}}(3) \ge 0.013629$, $c_{\mathrm{BE}}(4) \ge 0.020445$, $c_{\mathrm{BE}}(5) \ge 0.021942$, $c_{\mathrm{BE}}(6) \ge 0.021844$, $c_{\mathrm{BE}}(7) \ge 0.008486$, $c_{\mathrm{BE}}(8) \ge 0.003138$, $c_{\mathrm{BE}}(9) \ge 0.001115$, $c_{\mathrm{BE}}(10) \ge 0.000382$.
- **Universal Pen-and-Paper (Zero-Box) Optimal-$O(1/d)$ Lower Bound (Theorem 1.2(b)–(c), Claim `C03`):**
  $$c_{\mathrm{BE}}(d) \ge \frac{10^{-5}}{d} \quad (\forall\, d \ge 3), \qquad \kappa_{\mathrm{LSI}} \ge 5 \times 10^{-6}.$$
- **Exact $K=2$ Aubin–Talenti Optimality Threshold & Rational Upper Bounds (Theorem 1.3, Claim `C01`):**
  $a_{\mathrm{crit}}(d) = \frac{(d-2)(d+3)}{2(d+4)}$, giving exact integer-certified $c_{\mathrm{BE}}(3) \le 12949/25000$, $c_{\mathrm{BE}}(4) \le 21869/50000$, $c_{\mathrm{BE}}(6) \le 16679/50000$.
- **Collinear Multi-Bubble Axis-Reduction Upper Bounds & Gaussian Limit (Theorem 1.4, Claims `C04`–`C05`):**
  Beating $\min(4/(d+4), 2 - 2^{1-2/d})$ by $13.6\%$–$25.7\%$ across $d \in \{3,\dots,100\}$ ($c_{\mathrm{BE}}(3) \le 0.49357$, $c_{\mathrm{BE}}(4) \le 0.40642$, $c_{\mathrm{BE}}(6) \le 0.30145$, $c_{\mathrm{BE}}(7) \le 0.26698$), and
  $$\limsup_{d\to\infty}\, d\,c_{\mathrm{BE}}(d) \le 2.29670 < 4\ln 2 \approx 2.77259 \quad (-17.16\%), \qquad \kappa_{\mathrm{LSI}} \le 1.14835 < 2\ln 2.$$

## Repository Contents

- `verify_zero_float.py`: AST-audited (`0` float literals, `0` `float()` calls, `0` NumPy/SciPy imports) zero-float `Fraction` / 30-digit `mpmath.iv` certifier for Claims `C01`–`C05`.
- `certificates_cycle11.json`: Machine-certified output JSON matching every table and bound in the paper.
- `BianchiEgnellStability.lean`: 23 standalone `Init`-only Lean 4.36.0 theorems (`lean -DwarningAsError=true`; zero Mathlib, zero `sorryAx`, zero `Classical.choice`, zero `Lean.ofReduceBool`).
- `test_bianchi_egnell.py`: Adversarial `pytest -v -W error` regression suite (10/10 checks including AST audit, Lean build + axiom audit, and Gauss quadratic transform cross-checks).
- `make_figure.py` & `fig_bianchi_egnell.png`: Reproducible 4-panel overview figure.
- `paper.tex`, `references.bib`: LaTeX manuscript source (0 warnings).

## Reproducing All Checks

```bash
pip install mpmath pytest
python verify_zero_float.py
pytest -v -W error test_bianchi_egnell.py
lean -DwarningAsError=true BianchiEgnellStability.lean
```

## License

Code and Lean formalization: MIT License ([LICENSE](LICENSE)). Manuscript and figures: CC-BY-4.0. Certificate data: CC0-1.0.
