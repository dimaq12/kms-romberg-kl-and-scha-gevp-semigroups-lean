"""Fill the declaration inventory and the numerical section of the manuscript, and check that every
declaration cited in the text exists and that every declaration is cited exactly once.

Usage: python3 scripts/render_paper_inventory.py
"""
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import declaration_inventory as inv  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "kms_romberg_kl_and_scha_gevp_semigroups.tex"
LIB = "KmsRombergSchaGevp"


def inventory_block():
    data = inv.inventory()
    total = sum(len(v) for v in data.values())
    out = [rf"Total: {total} declarations (the prefix \code{{{LIB}.<Namespace>.}} is omitted below). "
           r"\begin{flushleft}"]
    for mod, names in data.items():
        short = [n.split(".", 2)[2] for n in names]
        out.append(rf"\texttt{{{mod}}} ({len(names)})\\")
        out.append(r"{\footnotesize " + ", ".join(rf"\code{{{n}}}" for n in short) + r"}\par\medskip")
    out.append(r"\end{flushleft}")
    return "\n".join(out)


def sci(x):
    mant, ex = f"{x:.1e}".split("e")
    return rf"{mant}\cdot10^{{{int(ex)}}}"


def pm(s, digits=3):
    return rf"${s['bias']:+.{digits}f}\pm{s['std_of_mean']:.{digits}f}$ & ${s['rmse_vs_exact']:.{digits}f}$"


def numerics_block():
    d = json.loads((ROOT / "scripts" / "kms_romberg_scha_gevp_verification.json").read_text())
    c1, c2, c3, c4, c5 = (d[k] for k in ("C1", "C2", "C3", "C4", "C5"))
    status = r"all checks pass (\code{all_ok} is true)." if d["all_ok"] else r"\textbf{not all checks pass}."
    u, tm, tor, br = c1["unique_root"], c1["two_mode"], c1["torsion_mode"], c1["brillouin"]
    lat = c2["lattice"]
    te = c2["trotter_err_cm"]
    trow = " & ".join(rf"${sci(te[str(n)])}$" for n in (8, 16, 32, 64, 128))
    rrow = (rf"$R(8,16,32)$: ${sci(c2['romberg_err_8_16_32_cm'])}$, $R(16,32,64)$: ${sci(c2['romberg_err_16_32_64_cm'])}$, "
            rf"$R(32,64,128)$: ${sci(c2['romberg_err_32_64_128_cm'])}$")
    pb, ps = c3["perturbation"]["bare"], c3["perturbation"]["scha"]
    dy = c3["fermi_dyad_lanczos_cm"]
    gf, gs = c3["gevp"]["fermi_trial"], c3["gevp"]["soft_trial"]
    Ek = c3["gevp"]["E_k_cm"]
    rows3 = "\n".join([
        rf"free Wiener, $n=32$ & {pm(c3['free_wiener'], 1)}\\",
        rf"Doob--OU, left point, $n=16$ & {pm(c3['doob_ou_lie'])}\\",
        rf"Jensen, $a=22$, $n=32$ & {pm(c3['jensen_22']['levels'])}\\",
        rf"Jensen, $a=22$, Romberg & {pm(c3['jensen_22']['romberg'])}\\",
        rf"cumulant, $a=22$, $n=32$ & {pm(c3['cumulant_22']['levels'])}\\",
        rf"cumulant, $a=22$, Romberg & {pm(c3['cumulant_22']['romberg'])}\\",
        rf"cumulant, $a=32$, $n=32$ & {pm(c3['cumulant_32']['levels'])}\\",
        rf"cumulant, $a=32$, Romberg & {pm(c3['cumulant_32']['romberg'])}\\",
        rf"untruncated, Romberg & {pm(c3['untruncated']['romberg'])}\\",
    ])
    rows4 = "\n".join([
        rf"Doob--OU, left point, $n=16$ & {pm(c4['doob_ou_lie'])}\\",
        rf"Jensen, $a=32$, Romberg & {pm(c4['jensen_32_romberg'])}\\",
        rf"cumulant, $a=32$, Romberg & {pm(c4['cumulant_32_romberg'])}\\",
        rf"cumulant, $a=64$, Romberg & {pm(c4['cumulant_64_romberg'])}\\",
    ])
    ref = c5["reference_untruncated"]
    out = [
        r"The script (NumPy and SciPy on one thread, seed $20261228$) writes \code{scripts/kms_romberg_scha_gevp_verification.json}; "
        r"two runs give byte-identical output, and " + status,
        r"\subsection*{C1: SCHA roots, coercivity and decoupling}",
        rf"For the six-mode system with the torsion amplitudes lowered to $0.95\,e^3\alpha_j^2/216$, the smallest eigenvalue of $6\diag(k)+G$ is ${u['min_eig_6diag_k4_plus_G']:.3f}$. "
        rf"Of $200$ random starts, {u['converged_starts']} converge, and all of them to the same root (spread ${sci(u['max_spread_of_roots'])}$), "
        rf"where the Hessian has smallest eigenvalue ${u['hessian_min_eig_at_root']:.2f}$. "
        rf"Example~\ref{{ex:two}} has exactly three roots on a $25\times25$ grid of starts, $(1,2)$, $(2,1)$ and $(r,r)$ with $r={tm['symmetric_root']:.6f}$. "
        rf"In Example~\ref{{ex:tor}} the gradient changes sign {tor['sign_changes_on_(0.05,20)']} times on $(0.05,20)$, at $s={tor['roots'][0]:.4f}$, ${tor['roots'][1]:.4f}$, ${tor['roots'][2]:.4f}$ "
        rf"(curvatures ${tor['curvatures'][0]:.3f}$, ${tor['curvatures'][1]:.3f}$, ${tor['curvatures'][2]:.3f}$), while the same mode without torsion has {c1['double_well_no_torsion_sign_changes']} sign change. "
        rf"On the ray of Example~\ref{{ex:three}}, $V={c1['three_branch']['V_at_t=10']:.0f}$ at $t=10$. "
        rf"At the six-mode SCHA minimiser ($\mathcal E={br['E_scha_cm']:.4f}\,\mathrm{{cm}}^{{-1}}$), $60$-point Gauss--Hermite quadrature of every one- and two-body term gives "
        rf"$|\EE_\Phi V_{{\mathrm{{res}}}}|={sci(abs(br['E_res_mean']))}$, Hermite residuals at most ${sci(br['max_abs_hermite_residual'])}$ and a gap-equation residual of ${sci(br['gap_equation_residual'])}$. "
        rf"The Fermi tadpoles $\EE_\Phi[q_aV_{{\mathrm{{res}}}}]$ are ${br['fermi_tadpole_E[q_a V_res]'][0]:.4f}$ and ${br['fermi_tadpole_E[q_a V_res]'][1]:.4f}$. "
        rf"The fixed point of the half-constant gap equation has energy ${br['halved_constants']['E_cm']:.4f}\,\mathrm{{cm}}^{{-1}}$, gradient ${br['halved_constants']['max_abs_grad']:.3f}$ and Hermite residual ${br['halved_constants']['max_abs_hermite_residual']:.3f}$.",
        r"\subsection*{C2: one torsional mode}",
        rf"One mode with $\omega=200\,\mathrm{{cm}}^{{-1}}$, $k=0.08$ and $(v,\alpha)=(0.35,1.3)$ has SCHA frequency $\Omega={c2['Omega']:.4f}$ (code units). At $\beta={c2['beta']:.0f}$ the exact projective energy is ${c2['E_proj_exact_cm']:.6f}\,\mathrm{{cm}}^{{-1}}$, equal to $E_0$ to the digits shown. "
        r"The discretised path integral is evaluated deterministically by transfer-operator quadrature on $1400$ points, with these errors in $\mathrm{cm}^{-1}$:",
        r"\begin{center}\small\begin{tabular}{ccccc}\toprule $n=8$ & $16$ & $32$ & $64$ & $128$\\\midrule",
        trow + r"\\",
        r"\bottomrule\end{tabular}\end{center}",
        rf"The ratio of the $32$- and $64$-slice errors is ${c2['raw_ratio_32_64']:.3f}$, consistent with $O(\tau^2)$. The Romberg errors are {rrow}; "
        rf"consecutive ratios ${c2['romberg_ratios'][0]:.1f}$ and ${c2['romberg_ratios'][1]:.1f}$ approach $64$ from below, and at the finest triple the Romberg error is ${sci(c2['romberg_over_raw_at_finest'])}$ times the raw $128$-slice error. "
        rf"With the {lat['active_KL']} leading KL coordinates on a shifted Korobov lattice of {lat['points_per_level']} points ({lat['replicates']} shifts) and the Jensen closure, the mode-locked levels have correlations ${lat['corr_8_16']:.3f}$ ($8$/$16$) and ${lat['corr_16_32']:.4f}$ ($16$/$32$). "
        rf"$\Var R/\Var E_{{32}}$ is ${lat['var_ratio_locked']:.3f}$ when the levels are locked and ${lat['var_ratio_independent']:.3f}$ when they are driven by independent shifts (Theorem~\ref{{thm:indep}}: $\ge2.22$ for equal variances).",
        r"\subsection*{C3: six modes}",
        rf"Lanczos gives $E_0={c3['E0_nmax14_cm']:.5f}\,\mathrm{{cm}}^{{-1}}$ with {c3['lanczos_states']['nmax14']} states ($N_{{\max}}=14$); with {c3['lanczos_states']['nmax12']} states ($N_{{\max}}=12$) it differs by ${sci(abs(c3['E0_change_cm']))}$. "
        rf"The SCHA energy ${c3['scha_upper_bound_cm']:.4f}$ is an upper bound. "
        rf"The Fermi pair appears at ${dy[0]:.3f}$ and ${dy[1]:.3f}\,\mathrm{{cm}}^{{-1}}$ above $E_0$, with $|1_a\rangle$ weight fractions ${c3['fermi_dyad_1a_character'][0]:.3f}$ and ${c3['fermi_dyad_1a_character'][1]:.3f}$. "
        rf"Second-order Rayleigh--Schr\"odinger perturbation theory about the bare frequencies (detuning ${pb['detuning_cm']:.1f}\,\mathrm{{cm}}^{{-1}}$, $W={pb['W_cm']:.2f}$) puts the $1_a$ level at ${pb['rspt2_nu_a_cm']:.2f}$, an error of ${pb['rspt2_err_on_1a_level_cm']:.1f}$. "
        rf"The deperturbed $2\times2$ block gives ${pb['gvpt2_dyad_cm'][0]:.2f}$ and ${pb['gvpt2_dyad_cm'][1]:.2f}$, with errors ${pb['gvpt2_err_on_1a_level_cm']:.2f}$ on the $1_a$ level and ${pb['gvpt2_max_dyad_err_cm']:.1f}$ at most. "
        rf"About the SCHA frequencies (detuning ${ps['detuning_cm']:.1f}$) the errors drop to ${ps['rspt2_err_on_1a_level_cm']:.2f}$ for second order and ${ps['gvpt2_err_on_1a_level_cm']:.2f}$ for the block (at most ${ps['gvpt2_max_dyad_err_cm']:.2f}$). "
        rf"For the GEVP with $\beta_1=1$, $\beta_2=2$ (code units) on $\{{|0\rangle,|1_a\rangle,|2_b\rangle\}}$ the estimates ${gf['Ehat_cm'][0]:.3f}$, ${gf['Ehat_cm'][1]:.2f}$, ${gf['Ehat_cm'][2]:.2f}$ lie above $E_0,E_1,E_2={Ek[0]:.3f}$, ${Ek[1]:.3f}$, ${Ek[2]:.3f}$. "
        rf"On $|0\rangle$ and the one-quantum states of the three softest modes they are ${gs['Ehat_cm'][0]:.4f}$, ${gs['Ehat_cm'][1]:.4f}$, ${gs['Ehat_cm'][2]:.4f}$, ${gs['Ehat_cm'][3]:.4f}$ against ${Ek[0]:.4f}$, ${Ek[1]:.4f}$, ${Ek[2]:.4f}$, ${Ek[3]:.4f}$. "
        rf"The estimated gap ${gs['gap_hat_cm']:.3f}$ against ${gs['gap_exact_cm']:.3f}$ carries no guarantee (Example~\ref{{ex:gap}}). "
        rf"The path-integral estimates at $\beta={c3['beta']:.0f}$ use $12$ replicates of {c3['paths_per_estimate']} paths ($8191$ lattice points for the reduced estimators). The table gives bias $\pm$ standard error of the mean, and root-mean-square error against Lanczos, in $\mathrm{{cm}}^{{-1}}$; $a$ is the number of active coordinates.",
        r"\begin{center}\small\begin{tabular}{lcc}\toprule estimator & bias & RMSE\\\midrule",
        rows3,
        r"\bottomrule\end{tabular}\end{center}",
        r"\subsection*{C4: fifty modes in ten blocks}",
        rf"The ten five-mode blocks each contain one Fermi pair, a second cubic term, a torsion and quartic couplings. Their frequencies span ${c4['frequency_range_cm'][0]:.0f}$--${c4['frequency_range_cm'][1]:.0f}\,\mathrm{{cm}}^{{-1}}$. "
        rf"Blockwise Lanczos with $N_{{\max}}=16$ and $18$ agrees to ${sci(c4['max_block_lanczos_change_cm'])}$, and the exact fifty-mode energy is $E_0={c4['E0_exact_cm']:.4f}\,\mathrm{{cm}}^{{-1}}$ (SCHA: ${c4['scha_upper_bound_cm']:.3f}$). "
        rf"The path-integral runs treat all fifty modes together, without the block structure, in a path space of dimension {c4['path_dimension']}, with $8$ replicates of $4093$ points ($4096$ paths for Doob--OU):",
        r"\begin{center}\small\begin{tabular}{lcc}\toprule estimator & bias & RMSE\\\midrule",
        rows4,
        r"\bottomrule\end{tabular}\end{center}",
        r"\subsection*{C5: fifty modes with all couplings}",
        rf"The six-mode system is extended by $44$ modes from $340$ to $3350\,\mathrm{{cm}}^{{-1}}$, six further Fermi terms and four torsions, with all {c5['couplings']} bi-quartic couplings nonzero. "
        rf"The untruncated mode-locked Romberg estimate (all coordinates sampled, no closure; $16$ replicates of $8192$ paths) is ${ref['mean']:.3f}\pm{ref['std_of_mean']:.3f}\,\mathrm{{cm}}^{{-1}}$ (SCHA: ${c5['scha_upper_bound_cm']:.3f}$). "
        rf"Against it, the $32$-coordinate Romberg estimates ($8$ replicates of $4093$ lattice points) differ by ${c5['cumulant_32_romberg']['bias']:+.3f}\pm{c5['cumulant_32_romberg']['std_of_mean']:.3f}$ (cumulant) and ${c5['jensen_32_romberg']['bias']:+.3f}\pm{c5['jensen_32_romberg']['std_of_mean']:.3f}$ (Jensen). "
        r"This truncation and closure bias is resolved well outside the reference error; here the second cumulant removes almost none of it.",
    ]
    return "\n".join(out)


def fill(text, name, body):
    pat = re.compile(rf"(%% BEGIN GENERATED:{name}\n).*?(%% END GENERATED:{name})", re.S)
    return pat.sub(lambda mt: mt.group(1) + body + "\n" + mt.group(2), text)


def main():
    t = TEX.read_text()
    t = fill(t, "inventory", inventory_block())
    t = fill(t, "numerics", numerics_block())
    TEX.write_text(t)
    data = inv.inventory()
    names = [n for v in data.values() for n in v]
    body = t.split("%% BEGIN GENERATED:inventory")[0]
    cited = re.findall(r"\\lean\{([^}]+)\}", body)
    missing = sorted(set(names) - set(cited))
    unknown = sorted(set(cited) - set(names))
    dup = sorted({c for c in cited if cited.count(c) > 1})
    listed = re.findall(r"\\code\{([^}]+)\}", t.split("%% BEGIN GENERATED:inventory")[1].split("%% END GENERATED:inventory")[0])
    listed = [x for x in listed if not x.startswith(LIB)]
    print("inventory", len(names), "cited", len(cited), "listed", len(listed),
          "missing", missing, "unknown", unknown, "duplicates", dup)
    if missing or unknown or dup or len(listed) != len(names) or len(cited) != len(names):
        sys.exit(1)


if __name__ == "__main__":
    main()
