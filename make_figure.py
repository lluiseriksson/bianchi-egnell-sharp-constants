#!/usr/bin/env python3
import json
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import hyp2f1

with open("certificates_cycle11.json", "r", encoding="utf-8") as f:
    cert = json.load(f)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

fig, axes = plt.subplots(2, 2, figsize=(11.2, 8.2), dpi=220)
fig.subplots_adjust(left=0.075, right=0.975, top=0.93, bottom=0.08, wspace=0.25, hspace=0.33)

# --- Panel (a): Two-sided envelope c_BE(d) across d = 3..100 (log-log) ---
ax = axes[0, 0]
ds_cont = np.logspace(np.log10(3), np.log10(100), 300)
spec_c = 4.0 / (ds_cont + 4.0)
twob_c = 2.0 - 2.0 ** (1.0 - 2.0 / ds_cont)
unif_lb = 1e-5 / ds_cont

c04 = cert["C04_multibubble_upper"]
ds_ub = np.array([int(k) for k in c04.keys()])
ubs = np.array([float(c04[str(d)]["certified_ub"]) for d in ds_ub])

c01 = cert["C01_exact_Q_K2"]
ds_k2 = np.array([3, 4, 6])
ubs_k2 = np.array([float(c01[str(d)]["q_exact_interval"][1]) for d in ds_k2])

c02 = cert["C02_low_d_lower"]
ds_lb = np.array([int(k) for k in c02.keys()])
lbs = np.array([float(c02[str(d)]["c_BE_all_cert_lb"]) for d in ds_lb])

ax.loglog(ds_cont, spec_c, "--", color="#64748b", lw=1.4, label=r"Spectral gap $4/(d+4)$")
ax.loglog(ds_cont, twob_c, ":", color="#7c3aed", lw=1.6, label=r"Two-bubble $2-2^{1-2/d}$")
ax.loglog(ds_ub, ubs, "o-", color="#dc2626", lw=2.0, ms=4.8, label=r"Certified 2/3-bubble UB (Thm. 4)")
ax.loglog(ds_k2, ubs_k2, "s", color="#ea580c", ms=6.0, zorder=5, label=r"Exact-$\mathbb{Q}$ $K=2$ UB (Thm. 3)")
ax.loglog(ds_lb, lbs, "D-", color="#0284c7", lw=1.8, ms=4.8, label=r"Certified low-$d$ LB (Thm. 2)")
ax.loglog(ds_cont, unif_lb, "-.", color="#0f766e", lw=1.6, label=r"Universal LB $10^{-5}/d$ (Thm. 2)")

# Shade certified allowed band
ub_interp = np.interp(np.log(ds_cont), np.log(ds_ub), np.log(ubs))
lb_low_interp = np.where(ds_cont <= 12, np.interp(np.log(np.minimum(ds_cont, 12)), np.log(ds_lb), np.log(lbs)), np.log(unif_lb))
ax.fill_between(ds_cont, np.exp(lb_low_interp), np.exp(ub_interp), color="#94a3b8", alpha=0.14)

ax.set_title(r"(a) Certified Two-Sided Envelope for $c_{\mathrm{BE}}(d)$")
ax.set_xlabel(r"Dimension $d$")
ax.set_ylabel(r"Stability constant $c_{\mathrm{BE}}(d)$")
ax.set_xlim(2.8, 110)
ax.set_ylim(2e-8, 1.3)
ax.grid(True, which="major", alpha=0.25)
ax.legend(loc="lower left", frameon=True, framealpha=0.92, ncol=1)

# --- Panel (b): Rescaled d * c_BE(d) and Gaussian LSI limit ---
ax = axes[0, 1]
ax.semilogx(ds_cont, ds_cont * spec_c, "--", color="#64748b", lw=1.5, label=r"$d\cdot \frac{4}{d+4}\to 4$")
ax.semilogx(ds_cont, ds_cont * twob_c, ":", color="#7c3aed", lw=1.7, label=r"$d(2-2^{1-2/d})\to 4\ln 2$")
ax.semilogx(ds_ub, ds_ub * ubs, "o-", color="#dc2626", lw=2.0, ms=5.0, label=r"Certified $d\cdot Q_{\mathrm{BE}}(u_{r,\alpha})$")

four_ln2 = 4.0 * math.log(2.0)
c05_3b = float(cert["C05_gaussian_lsi_upper"]["cosh_plus_alpha_3bubble"]["certified_limsup_d_cBE_ub"])
c05_1p = float(cert["C05_gaussian_lsi_upper"]["cosh_1param"]["certified_limsup_d_cBE_ub"])
ax.axhline(four_ln2, color="#7c3aed", lw=1.0, alpha=0.55)
ax.axhline(c05_3b, color="#b91c1c", lw=1.4, ls="-.", label=rf"Gaussian LSI UB $\leq {c05_3b:.4f}$ (Thm. 4)")
ax.axhspan(c05_3b, four_ln2, color="#fecaca", alpha=0.28)
ax.annotate(
    rf"$-17.2\%$ below $4\ln 2$",
    xy=(38, 0.5 * (c05_3b + four_ln2)),
    xytext=(38, 2.50),
    fontsize=8.3,
    color="#991b1b",
    fontweight="bold",
    ha="center",
)

ax.set_title(r"(b) Rescaled Upper Bounds $d\cdot c_{\mathrm{BE}}(d)$ & $d\to\infty$ Limit")
ax.set_xlabel(r"Dimension $d$")
ax.set_ylabel(r"Rescaled constant $d\cdot c_{\mathrm{BE}}(d)$")
ax.set_xlim(2.8, 115)
ax.set_ylim(1.2, 4.15)
ax.grid(True, which="major", alpha=0.25)
ax.legend(loc="lower right", frameon=True, framealpha=0.92)

# --- Panel (c): Exact K=2 Optimality Threshold gamma_0 + a_crit * gamma_2 <= 1 ---
ax = axes[1, 0]
rs = np.linspace(0.0, 0.995, 400)

def gamma_k(d, k, r):
    poch_n, poch_d = 1.0, 1.0
    for j in range(k):
        poch_n *= (d + 2) / 2.0 + j
        poch_d *= 2.0 * ((d + 1) / 2.0 + j)
    a = k / 2.0 + (d - 2) / 4.0
    b = k / 2.0 + d / 4.0
    c = k + (d + 1) / 2.0
    return (poch_n / poch_d) * (r ** k) * ((1.0 - r * r) ** ((d - 2) / 4.0)) * hyp2f1(a, b, c, r * r)

colors_c = [(3, "#0284c7", r"$d=3,\;a_{\mathrm{crit}}=3/7$"),
            (4, "#0f766e", r"$d=4,\;a_{\mathrm{crit}}=7/8$"),
            (6, "#d97706", r"$d=6,\;a_{\mathrm{crit}}=9/5$"),
            (10, "#9333ea", r"$d=10,\;a_{\mathrm{crit}}=26/7$")]
for d_val, col, lbl in colors_c:
    ac = (d_val - 2) * (d_val + 3) / (2.0 * (d_val + 4))
    y_val = gamma_k(d_val, 0, rs) + ac * gamma_k(d_val, 2, rs)
    ax.plot(rs, y_val, color=col, lw=1.9, label=lbl)
ax.axhline(1.0, color="#1e293b", ls="--", lw=1.1, label=r"Exact maximum $=1$ at $r=0$")
ax.set_title(r"(c) Exact $K=2$ Correlation $\gamma_0(d,r)+a_{\mathrm{crit}}(d)\gamma_2(d,r)\leq 1$")
ax.set_xlabel(r"Möbius radius $r = |b| \in [0, 1)$")
ax.set_ylabel(r"Axis correlation $\langle u_{d,a_{\mathrm{crit}}}, h_{r e_0}\rangle_{\mathcal{Q}}$")
ax.set_xlim(0.0, 1.0)
ax.set_ylim(0.0, 1.06)
ax.grid(True, alpha=0.25)
ax.legend(loc="lower left", frameon=True, framealpha=0.92)

# --- Panel (d): Pythagorean-Correlation Globalization curves for d = 3, 4, 6 ---
ax = axes[1, 1]
ts = np.linspace(0.002, 0.32, 500)

def ext_curve(d_val, t):
    mu2 = (d_val + 2.0) * (d_val + 4.0) / (d_val * (d_val - 2.0))
    p = 2.0 * d_val / (d_val - 2.0)
    a1 = (d_val / (d_val + 4.0)) * (p / 2.0)
    if d_val == 3:
        G = 1.0 + a1 * t + 20.0 * mu2**(-0.75) * t**1.5 + 15.0 * mu2**(-0.5) * t**2 + 6.0 * mu2**(-0.25) * t**2.5 + t**3
    elif d_val == 4:
        G = 1.0 + a1 * t + 4.0 * mu2**(-0.5) * t**1.5 + t**2
    else:
        G = 1.0 + a1 * t + t**(p / 2.0)
    F = G ** (2.0 / p)
    return 1.0 - F / (1.0 + t)

for d_val, col, tau_opt, lbl in [
    (3, "#0284c7", 0.0681, r"$d=3$: $c_{\mathrm{BE}}^+\geq 0.01388$"),
    (4, "#0f766e", 0.1364, r"$d=4$: $c_{\mathrm{BE}}^+\geq 0.02118$"),
    (6, "#d97706", 0.2161, r"$d=6$: $c_{\mathrm{BE}}^+\geq 0.02306$"),
    (7, "#9333ea", 0.0944, r"$d=7$: $c_{\mathrm{BE}}^+\geq 0.00869$"),
]:
    y_ext = ext_curve(d_val, ts)
    mask = y_ext >= 0
    ax.plot(ts[mask], y_ext[mask], color=col, lw=2.0, label=lbl)
    y_pk = float(ext_curve(d_val, tau_opt))
    ax.plot([tau_opt], [y_pk], "o", color=col, ms=5.5, zorder=5)

ax.set_title(r"(d) Pythagorean–Correlation Exterior Bound $1 - F_d(\tau)/(1+\tau)$")
ax.set_xlabel(r"Stopping energy threshold $\tau_*$")
ax.set_ylabel(r"Exterior stability lower bound")
ax.set_xlim(0.0, 0.31)
ax.set_ylim(0.0, 0.0325)
ax.grid(True, alpha=0.25)
ax.legend(loc="upper right", frameon=True, framealpha=0.95, ncol=2, fontsize=7.6)

fig.suptitle(r"Certified Two-Sided Bianchi–Egnell Sobolev Stability Constants ($d \geq 3$) and Gaussian LSI Limit",
             fontsize=11.5, fontweight="bold", y=0.975)
plt.savefig("fig_bianchi_egnell.png", dpi=220)
print("Saved fig_bianchi_egnell.png successfully.")
