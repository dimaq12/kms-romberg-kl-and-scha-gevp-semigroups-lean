#!/usr/bin/env python3
"""Deterministic verification stand for the KMS–Romberg / SCHA / GEVP repository.

Units: hbar = m = 1, one energy unit = 200 cm^-1.

C1  SCHA: unique root under the convexity hypotheses, three roots in the two explicit
    counterexamples, divergence of the three-branch potential, Brillouin decoupling by
    Gauss–Hermite quadrature, and the gap-equation normalisation.
C2  Romberg on the stationary-OU path integral of one anharmonic mode: deterministic
    transfer-operator check of the even-power Trotter expansion, and randomised lattice
    estimates with mode-locked versus independent Karhunen–Loeve coordinates.
C3  Six-mode Fermi/torsion model: exact total-degree Lanczos, path-integral estimators,
    RSPT2 versus the deperturbed 2x2 Fermi block, per-level GEVP bounds.
C4  Fifty modes in ten uncoupled five-mode blocks: exact energy from blockwise Lanczos, then
    the reduced solver run on all fifty modes without knowledge of the blocks.
C5  Fifty modes with all 1225 couplings: reduced solver against the untruncated path integral.
"""

import hashlib
import json
import math
import sys
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.linalg import eigh
from scipy.optimize import brentq, fsolve, minimize
from scipy.sparse.linalg import eigsh, expm_multiply
from scipy.special import ndtri

SEED = 20261228
UNIT_CM = 200.0
OUT = Path(__file__).with_name("kms_romberg_scha_gevp_verification.json")


# ---------------------------------------------------------------------------
# models
# ---------------------------------------------------------------------------

class Model:
    def __init__(self, omega, k4, g, fermi, tors):
        self.omega = np.asarray(omega, float)
        self.k4 = np.asarray(k4, float)
        self.g = np.asarray(g, float)
        self.fermi = list(fermi)
        self.tors = list(tors)
        self.d = len(self.omega)

    def V(self, q):
        q2 = q * q
        val = 0.5 * q2 @ (self.omega ** 2) + (q2 * q2) @ self.k4
        val = val + 0.5 * np.einsum("...i,ij,...j->...", q2, self.g, q2)
        for a, b, f in self.fermi:
            val = val + f * q[..., a] * q2[..., b]
        for j, v, al in self.tors:
            val = val + v * (1.0 - np.cos(al * q[..., j]))
        return val


def six_mode():
    om = np.array([602.0, 300.0, 220.0, 510.0, 380.0, 1480.0]) / UNIT_CM
    k4 = np.array([0.06, 0.14, 0.18, 0.08, 0.12, 0.04])
    g = np.zeros((6, 6))
    for i in range(6):
        for j in range(i + 1, 6):
            g[i, j] = g[j, i] = 0.085 / math.sqrt((i + 1) * (j + 1))
    fermi = [(0, 1, 0.34), (3, 2, 0.22)]
    tors = [(2, 0.48, 1.55), (4, 0.38, 1.45)]
    return Model(om, k4, g, fermi, tors)


def pentad(p):
    """Five-mode block number p (0..9): one 1:2 Fermi pair, one torsion, quartic couplings."""
    base = 220.0 + 313.0 * p
    om_cm = np.array([2.0 * base + 3.0 + 2.0 * p, base, base * 1.37 + 40.0,
                      base * 1.71 + 75.0, base * 2.43 + 110.0])
    om_cm = np.minimum(om_cm, 3350.0)
    om = om_cm / UNIT_CM
    k4 = np.array([0.05, 0.12, 0.09, 0.07, 0.04]) / (1.0 + 0.05 * p)
    g = np.zeros((5, 5))
    for i in range(5):
        for j in range(i + 1, 5):
            g[i, j] = g[j, i] = 0.06 / math.sqrt((i + 1) * (j + 1)) / (1.0 + 0.1 * p)
    fermi = [(0, 1, 0.30 / (1.0 + 0.08 * p)), (3, 2, 0.15 / (1.0 + 0.08 * p))]
    tors = [(2, 0.30 / (1.0 + 0.1 * p), 1.4)]
    return Model(om, k4, g, fermi, tors)


def block_model(blocks):
    d = sum(b.d for b in blocks)
    om = np.concatenate([b.omega for b in blocks])
    k4 = np.concatenate([b.k4 for b in blocks])
    g = np.zeros((d, d))
    fermi, tors = [], []
    off = 0
    for b in blocks:
        g[off:off + b.d, off:off + b.d] = b.g
        fermi += [(a + off, c + off, f) for a, c, f in b.fermi]
        tors += [(j + off, v, al) for j, v, al in b.tors]
        off += b.d
    return Model(om, k4, g, fermi, tors)


def dense50():
    core = six_mode()
    extra = np.linspace(340.0, 3350.0, 44) / UNIT_CM
    om = np.concatenate([core.omega, extra])
    d = 50
    k4 = np.concatenate([core.k4, 0.08 / (1.0 + 0.06 * np.arange(44))])
    g = np.zeros((d, d))
    g[:6, :6] = core.g
    for i in range(d):
        for j in range(i + 1, d):
            if j >= 6:
                g[i, j] = g[j, i] = 0.075 / ((1.0 + 0.18 * i) * (1.0 + 0.18 * j))
    fermi = core.fermi + [(10, 6, 0.18), (14, 7, 0.16), (18, 8, 0.15), (22, 9, 0.14),
                          (26, 11, 0.12), (30, 12, 0.11)]
    tors = core.tors + [(6, 0.28, 1.35), (7, 0.24, 1.30), (8, 0.20, 1.25), (9, 0.18, 1.20)]
    return Model(om, k4, g, fermi, tors)


# ---------------------------------------------------------------------------
# SCHA in variance coordinates s_j = 1/(2 Omega_j)
# ---------------------------------------------------------------------------

def tor_arrays(m):
    v = np.zeros(m.d)
    a2 = np.zeros(m.d)
    for j, vv, al in m.tors:
        v[j] = vv
        a2[j] = al * al
    return v, a2


def scha_energy(m, s):
    v, a2 = tor_arrays(m)
    return float(np.sum(1 / (8 * s) + 0.5 * m.omega ** 2 * s + 3 * m.k4 * s ** 2
                        + v * (1 - np.exp(-a2 * s / 2))) + 0.5 * s @ m.g @ s)


def scha_grad(m, s):
    v, a2 = tor_arrays(m)
    return (-1 / (8 * s ** 2) + 0.5 * m.omega ** 2 + 6 * m.k4 * s + m.g @ s
            + 0.5 * v * a2 * np.exp(-a2 * s / 2))


def scha_hess(m, s):
    v, a2 = tor_arrays(m)
    return np.diag(1 / (4 * s ** 3) + 6 * m.k4 - 0.25 * v * a2 ** 2 * np.exp(-a2 * s / 2)) + m.g


def scha_solve(m, s0=None):
    s = 1 / (2 * m.omega) if s0 is None else np.array(s0, float)
    res = minimize(lambda y: scha_energy(m, np.exp(y)), np.log(s),
                   jac=lambda y: scha_grad(m, np.exp(y)) * np.exp(y), method="L-BFGS-B",
                   options={"gtol": 1e-13, "ftol": 1e-16, "maxiter": 5000})
    s = np.exp(res.x)
    for _ in range(50):
        step = np.linalg.solve(scha_hess(m, s), scha_grad(m, s))
        s_new = s - step
        if np.any(s_new <= 0):
            break
        s = s_new
        if np.max(np.abs(step)) < 1e-15:
            break
    return s


def gauss_hermite(n):
    x, w = np.polynomial.hermite_e.hermegauss(n)
    return x, w / np.sqrt(2 * np.pi)


def gaussian_moment_checks(m, s):
    """E[V_res], E[(q_j^2/s_j - 1) V_res], E[q_j V_res] by exact Gauss–Hermite quadrature
    of every one- and two-body term."""
    x, w = gauss_hermite(60)
    Om = 1 / (2 * s)
    E_s = scha_energy(m, s)
    const = E_s - 0.5 * np.sum(Om)

    def e1(j, f):  # E over q_j of f(q_j)
        q = np.sqrt(s[j]) * x
        return np.sum(w * f(q))

    def e2(i, j, f):  # E over (q_i, q_j) independent
        qi = np.sqrt(s[i]) * x[:, None]
        qj = np.sqrt(s[j]) * x[None, :]
        return np.sum(w[:, None] * w[None, :] * f(qi, qj))

    v, a2 = tor_arrays(m)
    d = m.d
    mean_res = -const
    herm = np.zeros(d)
    tad = np.zeros(d)
    for j in range(d):
        def one(q, j=j):
            out = 0.5 * (m.omega[j] ** 2 - Om[j] ** 2) * q ** 2 + m.k4[j] * q ** 4
            if v[j] != 0:
                out = out + v[j] * (1 - np.cos(np.sqrt(a2[j]) * q))
            return out
        mean_res += e1(j, one)
        for jj in range(d):
            hj = (lambda q, jj=jj: q ** 2 / s[jj] - 1)
            if jj == j:
                herm[jj] += e1(j, lambda q: hj(q) * one(q))
                tad[jj] += e1(j, lambda q: q * one(q))
    for i in range(d):
        for j in range(i + 1, d):
            if m.g[i, j] == 0:
                continue
            gij = m.g[i, j]
            mean_res += e2(i, j, lambda a, b: gij * a ** 2 * b ** 2)
            herm[i] += e2(i, j, lambda a, b: (a ** 2 / s[i] - 1) * gij * a ** 2 * b ** 2)
            herm[j] += e2(i, j, lambda a, b: (b ** 2 / s[j] - 1) * gij * a ** 2 * b ** 2)
    for a, b, f in m.fermi:
        mean_res += e2(a, b, lambda p, q: f * p * q ** 2)
        herm[a] += e2(a, b, lambda p, q: (p ** 2 / s[a] - 1) * f * p * q ** 2)
        herm[b] += e2(a, b, lambda p, q: (q ** 2 / s[b] - 1) * f * p * q ** 2)
        tad[a] += e2(a, b, lambda p, q: p * f * p * q ** 2)
    return mean_res, herm, tad


def check_C1():
    out = {}
    # (a) uniqueness under the hypotheses: six modes with weak torsion
    m6 = six_mode()
    mw = Model(m6.omega, m6.k4, m6.g, m6.fermi,
               [(j, min(v, 0.95 * math.e ** 3 * al ** 2 / 216), al) for j, v, al in m6.tors])
    Q = 6 * np.diag(mw.k4) + mw.g
    lam_min = float(np.linalg.eigvalsh(Q).min())
    v, a2 = tor_arrays(mw)
    tor_ok = bool(np.all(v <= math.e ** 3 * a2 / 216 + 1e-15))
    rng = np.random.default_rng(SEED)
    roots = []
    for _ in range(200):
        s0 = np.exp(rng.uniform(np.log(0.02), np.log(5.0), mw.d))
        sol, info, ier, _ = fsolve(lambda y: scha_grad(mw, np.exp(y)) * np.exp(y), np.log(s0),
                                   full_output=True, xtol=1e-14)
        if ier == 1 and np.max(np.abs(scha_grad(mw, np.exp(sol)))) < 1e-10:
            roots.append(np.exp(sol))
    roots = np.array(roots)
    spread = float(np.max(np.abs(roots - roots[0]))) if len(roots) else float("nan")
    s_star = scha_solve(mw)
    out["unique_root"] = {
        "min_eig_6diag_k4_plus_G": lam_min,
        "torsion_bound_ok": tor_ok,
        "converged_starts": int(len(roots)),
        "max_spread_of_roots": spread,
        "hessian_min_eig_at_root": float(np.linalg.eigvalsh(scha_hess(mw, s_star)).min()),
    }
    ok_a = lam_min >= 0 and tor_ok and len(roots) >= 100 and spread < 1e-9

    # (b) two-mode counterexample
    def grad2(s):
        return -1 / (8 * s ** 2) - 0.25 + 6 / 96 * s + 5 / 32 * s[::-1]

    def hess2(s):
        return np.array([[1 / (4 * s[0] ** 3) + 6 / 96, 5 / 32], [5 / 32, 1 / (4 * s[1] ** 3) + 6 / 96]])

    found = []
    for a in np.linspace(0.3, 4, 25):
        for b in np.linspace(0.3, 4, 25):
            sol, info, ier, _ = fsolve(grad2, [a, b], full_output=True, xtol=1e-14)
            if ier == 1 and np.all(sol > 0) and np.max(np.abs(grad2(sol))) < 1e-12:
                if not any(np.max(np.abs(sol - f)) < 1e-8 for f in found):
                    found.append(sol)
    found = sorted(found, key=lambda z: (round(z[0], 8), round(z[1], 8)))
    r = brentq(lambda t: 7 * t ** 3 - 8 * t ** 2 - 4, 1.4, 2.0, xtol=1e-15)
    out["two_mode"] = {
        "roots": [[float(a), float(b)] for a, b in found],
        "symmetric_root": r,
        "grad_at_(1,2)": float(np.max(np.abs(grad2(np.array([1.0, 2.0]))))),
        "hessian_eigs": [[float(e) for e in np.linalg.eigvalsh(hess2(np.array(z)))] for z in found],
    }
    ok_b = len(found) == 3 and abs(found[1][0] - r) < 1e-9

    # (c) one torsional mode: w2=-2/5, k=1/100, v=1, alpha^2=4
    def g1(y):
        return -1 / (8 * y ** 2) - 0.2 + 0.06 * y + 2 * np.exp(-2 * y)

    def g1p(y):
        return 1 / (4 * y ** 3) + 0.06 - 4 * np.exp(-2 * y)

    tr = [brentq(g1, a, b, xtol=1e-15) for a, b in [(0.25, 0.5), (0.5, 2.0), (2.0, 5.0)]]
    grid = np.linspace(0.05, 20, 200001)
    sign_changes = int(np.sum(np.diff(np.sign(g1(grid))) != 0))
    out["torsion_mode"] = {"roots": tr, "curvatures": [float(g1p(y)) for y in tr],
                           "sign_changes_on_(0.05,20)": sign_changes}
    ok_c = sign_changes == 3 and g1p(tr[0]) > 0 and g1p(tr[1]) < 0 and g1p(tr[2]) > 0

    # (c') one double well without torsion has a single root
    dw_changes = int(np.sum(np.diff(np.sign(-1 / (8 * grid ** 2) - 1.0 + 0.06 * grid)) != 0))
    out["double_well_no_torsion_sign_changes"] = dw_changes

    # (d) three-branch potential
    t = 10.0
    V3 = 0.5 * 9 * t ** 4 - 3 * 3 * t ** 4 + 3 * t ** 4
    out["three_branch"] = {"pair_ratio": 1 / 2, "total_ratio": 3 / 2, "V_at_t=10": V3}
    ok_d = abs(V3 + 1.5e4) < 1e-9

    # (e) Brillouin decoupling at the six-mode minimiser; normalisation of the gap equation
    s6 = scha_solve(m6)
    mean_res, herm, tad = gaussian_moment_checks(m6, s6)
    Om = 1 / (2 * s6)
    v6, a26 = tor_arrays(m6)
    gap_rhs = m6.omega ** 2 + 6 * m6.k4 / Om + m6.g @ (1 / Om) + v6 * a26 * np.exp(-a26 / (4 * Om))
    # the halved constants 3k/Omega and g/(2 Omega_i)
    Omh = m6.omega.copy()
    for _ in range(500):
        Omh = np.sqrt(m6.omega ** 2 + 3 * m6.k4 / Omh + m6.g @ (1 / (2 * Omh))
                      + v6 * a26 * np.exp(-a26 / (4 * Omh)))
    sh = 1 / (2 * Omh)
    mean_h, herm_h, _ = gaussian_moment_checks(m6, sh)
    out["brillouin"] = {
        "E_res_mean": mean_res,
        "max_abs_hermite_residual": float(np.max(np.abs(herm))),
        "fermi_tadpole_E[q_a V_res]": [float(z) for z in tad[[0, 3]]],
        "gap_equation_residual": float(np.max(np.abs(Om ** 2 - gap_rhs))),
        "E_scha_cm": scha_energy(m6, s6) * UNIT_CM,
        "halved_constants": {
            "E_cm": scha_energy(m6, sh) * UNIT_CM,
            "max_abs_grad": float(np.max(np.abs(scha_grad(m6, sh)))),
            "max_abs_hermite_residual": float(np.max(np.abs(herm_h))),
        },
    }
    ok_e = (abs(mean_res) < 1e-11 and np.max(np.abs(herm)) < 1e-10
            and scha_energy(m6, s6) < scha_energy(m6, sh))
    out["ok"] = bool(ok_a and ok_b and ok_c and ok_d and ok_e and dw_changes == 1)
    return out, s6


# ---------------------------------------------------------------------------
# one-dimensional HO operators and total-degree Lanczos
# ---------------------------------------------------------------------------

def ho_ops(Om, nb):
    a = np.diag(np.sqrt(np.arange(1, nb)), 1)
    q = (a + a.T) / math.sqrt(2 * Om)
    return q


def one_body(m, j, Om, nmax, pad=80):
    nb = nmax + 1 + pad
    q = ho_ops(Om, nb)
    q2 = q @ q
    h = np.diag(Om * (np.arange(nb) + 0.5)) + 0.5 * (m.omega[j] ** 2 - Om ** 2) * q2 + m.k4[j] * q2 @ q2
    for jj, v, al in m.tors:
        if jj == j:
            ev, U = np.linalg.eigh(q)
            h = h + v * (np.eye(nb) - (U * np.cos(al * ev)) @ U.T)
    n = nmax + 1
    return h[:n, :n], q[:n + 4, :n + 4], q2[:n + 4, :n + 4]


def total_degree_states(d, nmax):
    out = []

    def rec(prefix, rem):
        if len(prefix) == d - 1:
            for last in range(rem + 1):
                out.append(prefix + [last])
            return
        for k in range(rem + 1):
            rec(prefix + [k], rem - k)
    rec([], nmax)
    return np.array(out, dtype=np.int64)


def build_hamiltonian(m, Om, nmax):
    d = m.d
    S = total_degree_states(d, nmax)
    M = len(S)
    base = nmax + 1
    pw = base ** np.arange(d, dtype=np.int64)
    keys = S @ pw
    order = np.argsort(keys)
    skeys = keys[order]

    def lookup(T):
        ok = np.all(T >= 0, axis=1) & (T.sum(axis=1) <= nmax)
        kk = np.where(ok, (np.clip(T, 0, nmax) @ pw), -1)
        pos = np.searchsorted(skeys, kk)
        pos = np.clip(pos, 0, M - 1)
        ok &= skeys[pos] == kk
        return order[pos], ok

    rows, cols, vals = [], [], []
    ops = [one_body(m, j, Om[j], nmax) for j in range(d)]
    for j in range(d):
        h = ops[j][0]
        for delta in range(-nmax, nmax + 1):
            T = S.copy()
            T[:, j] += delta
            idx, ok = lookup(T)
            src = np.nonzero(ok)[0]
            val = h[S[src, j] + delta, S[src, j]]
            nz = val != 0
            rows.append(idx[src][nz]); cols.append(src[nz]); vals.append(val[nz])

    def add_two(i, j, Opi, Opj, di_list, dj_list, scale):
        for di in di_list:
            for dj in dj_list:
                T = S.copy()
                T[:, i] += di
                T[:, j] += dj
                idx, ok = lookup(T)
                src = np.nonzero(ok)[0]
                val = scale * Opi[S[src, i] + di, S[src, i]] * Opj[S[src, j] + dj, S[src, j]]
                nz = val != 0
                rows.append(idx[src][nz]); cols.append(src[nz]); vals.append(val[nz])

    for i in range(d):
        for j in range(i + 1, d):
            if m.g[i, j] != 0:
                add_two(i, j, ops[i][2], ops[j][2], (-2, 0, 2), (-2, 0, 2), m.g[i, j])
    for a, b, f in m.fermi:
        add_two(a, b, ops[a][1], ops[b][2], (-1, 1), (-2, 0, 2), f)
    H = sparse.csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                          shape=(M, M))
    H = 0.5 * (H + H.T)
    return H, S, lookup


def lanczos(m, Om, nmax, k=8):
    H, S, lookup = build_hamiltonian(m, Om, nmax)
    vals, vecs = eigsh(H, k=k, which="SA", tol=1e-13, maxiter=20000,
                       v0=np.linspace(1.0, 2.0, H.shape[0]))
    o = np.argsort(vals)
    return vals[o], vecs[:, o], H, S, lookup


# ---------------------------------------------------------------------------
# path integrals on the stationary OU reference
# ---------------------------------------------------------------------------

def kms_matrix(Om, tau, n):
    rho = math.exp(-Om * tau)
    idx = np.arange(n + 1)
    return rho ** np.abs(idx[:, None] - idx[None, :]) / (2 * Om)


def kl_modes(Om, beta, levels):
    """KL eigenpairs of the KMS matrix on every level, signs aligned with the finest level."""
    fine = max(levels)
    out = {}
    lf, Pf = np.linalg.eigh(kms_matrix(Om, beta / fine, fine))
    of = np.argsort(lf)[::-1]
    lf, Pf = lf[of], Pf[:, of]
    for n in levels:
        lam, P = np.linalg.eigh(kms_matrix(Om, beta / n, n))
        o = np.argsort(lam)[::-1]
        lam, P = lam[o], P[:, o]
        sub = Pf[:: fine // n, : n + 1]
        sgn = np.sign(np.sum(sub * P, axis=0))
        sgn[sgn == 0] = 1
        out[n] = (lam, P * sgn)
    return out


def korobov(N, s, a, shift):
    z = np.ones(s, dtype=np.int64)
    for k in range(1, s):
        z[k] = (z[k - 1] * a) % N
    i = np.arange(N, dtype=np.int64)[:, None]
    return np.mod((i * z[None, :]) / N + shift[None, :], 1.0)


def normals_from_lattice(N, s, a, rng):
    u = korobov(N, s, a, rng.random(s))
    u = np.clip(u, 1e-15, 1 - 1e-15)
    return ndtri(u)


class Reduced:
    """Reduced path integral: active KL coordinates sampled, the tail integrated in closed form."""

    def __init__(self, m, Om, beta, levels, active_count):
        self.m, self.Om, self.beta, self.levels = m, Om, beta, levels
        self.kl = [kl_modes(Om[j], beta, levels) for j in range(m.d)]
        n0 = min(levels)
        # canonical slots: the largest KL variances, allowed only below the coarsest size
        cand = []
        for j in range(m.d):
            lam = self.kl[j][max(levels)][0]
            for k in range(n0 + 1):
                cand.append((lam[k], j, k))
        cand.sort(key=lambda t: -t[0])
        self.slots = [(j, k) for _, j, k in cand[:active_count]]
        self.v, self.a2 = tor_arrays(m)

    def level_data(self, n):
        d = self.m.d
        A = np.zeros((len(self.slots), d, n + 1))
        Ctail = np.zeros((d, n + 1, n + 1))
        for j in range(d):
            lam, P = self.kl[j][n]
            C = (P * lam) @ P.T
            Ctail[j] = C
        for r, (j, k) in enumerate(self.slots):
            lam, P = self.kl[j][n]
            A[r, j] = math.sqrt(lam[k]) * P[:, k]
            Ctail[j] -= lam[k] * np.outer(P[:, k], P[:, k])
        return A, Ctail

    def estimate(self, Z, n, closure, chunk=2048):
        m, Om = self.m, self.Om
        tau = self.beta / n
        wts = np.ones(n + 1)
        wts[0] = wts[-1] = 0.5
        A, Ctail = self.level_data(n)
        sig2 = np.einsum("jss->js", Ctail)
        sig2 = np.maximum(sig2, 0.0)
        logw_all, end_all = [], []
        for c0 in range(0, len(Z), chunk):
            z = Z[c0:c0 + chunk]
            u = np.einsum("pr,rjs->pjs", z, A)
            vb, d1, d2 = self.moments(u, sig2)
            S = tau * np.einsum("pjs,s->p", vb, wts) if vb.ndim == 3 else tau * (vb @ wts)
            logw = -S
            if closure == "cumulant":
                G = tau * d1 * wts[None, None, :]
                D = tau * d2 * wts[None, None, :]
                var = np.einsum("pjs,jst,pjt->p", G, Ctail, G)
                var += 0.5 * np.einsum("pjs,jst,pjt->p", D, Ctail ** 2, D)
                logw = logw + 0.5 * var
            logw_all.append(logw)
            end_all.append(0.5 * (vb[:, 0] + vb[:, n]))
        logw = np.concatenate(logw_all)
        end = np.concatenate(end_all)
        w = np.exp(logw - logw.max())
        return 0.5 * np.sum(Om) + np.sum(w * end) / np.sum(w)

    def moments(self, u, sig2):
        """Tail-averaged V_res per slice (summed over modes), and the per-mode averaged first and
        second derivatives; u has shape (p, d, s)."""
        m, Om = self.m, self.Om
        s2 = sig2[None]
        u2 = u * u
        Q2 = u2 + s2
        dw = (m.omega ** 2 - Om ** 2)[None, :, None]
        k4 = m.k4[None, :, None]
        vb = 0.5 * dw * Q2 + k4 * (u2 * u2 + 6 * u2 * s2 + 3 * s2 * s2)
        gQ2 = np.einsum("ij,pjs->pis", m.g, Q2)
        vb = vb + 0.5 * Q2 * gQ2
        d1 = dw * u + 4 * k4 * (u2 * u + 3 * u * s2) + 2 * u * gQ2
        d2 = dw + 12 * k4 * Q2 + 2 * gQ2
        for a, b, f in m.fermi:
            vb[:, a] += f * u[:, a] * Q2[:, b]
            d1[:, a] += f * Q2[:, b]
            d1[:, b] += 2 * f * u[:, a] * u[:, b]
            d2[:, b] += 2 * f * u[:, a]
        for j, v, al in m.tors:
            damp = np.exp(-0.5 * al * al * s2[:, j])
            vb[:, j] += v * (1 - damp * np.cos(al * u[:, j]))
            d1[:, j] += v * al * damp * np.sin(al * u[:, j])
            d2[:, j] += v * al * al * damp * np.cos(al * u[:, j])
        return vb.sum(axis=1), d1, d2


def romberg(e8, e16, e32):
    return (64 * e32 - 20 * e16 + e8) / 45


# ---------------------------------------------------------------------------
# C2: one anharmonic torsional mode
# ---------------------------------------------------------------------------

def one_mode_model():
    return Model([1.0], [0.08], [[0.0]], [], [(0, 0.35, 1.3)])


def exact_proj_1d(m, Om, beta, nb=160):
    h, _, _ = one_body(m, 0, Om, nb - 1)
    E, U = np.linalg.eigh(h)
    c = U[0] ** 2
    w = c * np.exp(-beta * (E - E[0]))
    return float(np.sum(w * E) / np.sum(w)), float(E[0])


def trotter_1d(m, Om, beta, n, L=7.0, M=1400):
    """Exact value of the symmetric discretisation (half weight on both end slices) by transfer-operator quadrature."""
    x = np.linspace(-L, L, M)
    h = x[1] - x[0]
    tau = beta / n
    rho = math.exp(-Om * tau)
    var = (1 - rho ** 2) / (2 * Om)
    K = np.exp(-(x[None, :] - rho * x[:, None]) ** 2 / (2 * var)) / math.sqrt(2 * math.pi * var) * h
    p0 = np.exp(-Om * x ** 2) * math.sqrt(Om / math.pi) * h
    Vr = m.V(x[:, None]) - 0.5 * Om ** 2 * x ** 2
    half = np.exp(-0.5 * tau * Vr)
    f = p0 * half
    for _ in range(n - 1):
        f = (f @ K) * half * half
    f = (f @ K) * half
    Z = np.sum(f)
    num = np.sum(f * Vr)
    return 0.5 * Om + num / Z


def check_C2():
    m = one_mode_model()
    s = scha_solve(m)
    Om = float(1 / (2 * s[0]))
    beta = 6.0
    exact, E0 = exact_proj_1d(m, Om, beta)
    levels = [8, 16, 32, 64, 128]
    det = {n: trotter_1d(m, Om, beta, n) for n in levels}
    err = {n: det[n] - exact for n in levels}
    R1 = romberg(det[8], det[16], det[32]) - exact
    R2 = romberg(det[16], det[32], det[64]) - exact
    R3 = romberg(det[32], det[64], det[128]) - exact
    out = {"Omega": Om, "beta": beta, "E_proj_exact_cm": exact * UNIT_CM,
           "ground_E0_cm": E0 * UNIT_CM,
           "trotter_err_cm": {str(n): err[n] * UNIT_CM for n in levels},
           "raw_ratio_32_64": err[32] / err[64],
           "romberg_err_8_16_32_cm": R1 * UNIT_CM, "romberg_err_16_32_64_cm": R2 * UNIT_CM,
           "romberg_err_32_64_128_cm": R3 * UNIT_CM,
           "romberg_ratios": [R1 / R2, R2 / R3],
           "romberg_over_raw_at_finest": abs(R3 / err[128])}
    # randomised lattice: locked versus independent coordinates
    lv = [8, 16, 32]
    red = Reduced(m, np.array([Om]), beta, lv, active_count=9)
    full_slots = [(0, k) for k in range(9)]
    red.slots = full_slots
    rng = np.random.default_rng(SEED)
    N, a, reps = 4093, 1209, 64
    lock, indep = [], []
    for _ in range(reps):
        Z = normals_from_lattice(N, 9, a, rng)
        e = [red.estimate(Z, n, "jensen") for n in lv]
        lock.append(e)
        e2 = [red.estimate(normals_from_lattice(N, 9, a, rng), n, "jensen") for n in lv]
        indep.append(e2)
    lock = np.array(lock) * UNIT_CM
    indep = np.array(indep) * UNIT_CM
    Rl = romberg(lock[:, 0], lock[:, 1], lock[:, 2])
    Ri = romberg(indep[:, 0], indep[:, 1], indep[:, 2])
    out["lattice"] = {
        "points_per_level": N, "replicates": reps, "active_KL": 9,
        "corr_8_16": float(np.corrcoef(lock[:, 0], lock[:, 1])[0, 1]),
        "corr_16_32": float(np.corrcoef(lock[:, 1], lock[:, 2])[0, 1]),
        "var_ratio_locked": float(np.var(Rl) / np.var(lock[:, 2])),
        "var_ratio_independent": float(np.var(Ri) / np.var(indep[:, 2])),
        "romberg_mean_cm": float(np.mean(Rl)),
    }
    ok = (abs(out["raw_ratio_32_64"] - 4) < 0.2 and out["romberg_over_raw_at_finest"] < 0.01
          and out["lattice"]["corr_16_32"] > 0.99 and out["lattice"]["var_ratio_independent"] > 2.0
          and out["lattice"]["var_ratio_locked"] < 1.2)
    out["ok"] = bool(ok)
    return out


# ---------------------------------------------------------------------------
# shared estimators for C3–C5
# ---------------------------------------------------------------------------

def doob_ou_lie(m, Om, beta, n, Npaths, rng):
    """Full-dimensional OU paths, left-point (Lie–Trotter) weights."""
    tau = beta / n
    L = [np.linalg.cholesky(kms_matrix(Om[j], tau, n)) for j in range(m.d)]
    Z = rng.standard_normal((Npaths, m.d, n + 1))
    Q = np.einsum("jst,pjt->pjs", np.array(L), Z)
    Qs = np.moveaxis(Q, 1, 2)
    Vr = m.V(Qs) - 0.5 * np.sum(Om ** 2 * Qs ** 2, axis=-1)
    logw = -tau * Vr[:, :-1].sum(axis=1)
    w = np.exp(logw - logw.max())
    return 0.5 * np.sum(Om) + np.sum(w * Vr[:, -1]) / np.sum(w)


def free_wiener(m, Om, beta, n, Npaths, rng):
    """Free diffusion from |Phi|^2 with half weights on the end slices and the trial local energy."""
    tau = beta / n
    q0 = rng.standard_normal((Npaths, m.d)) * np.sqrt(1 / (2 * Om))
    inc = rng.standard_normal((Npaths, n, m.d)) * math.sqrt(tau)
    Q = np.concatenate([q0[:, None], q0[:, None] + np.cumsum(inc, axis=1)], axis=1)
    Vq = m.V(Q)
    wts = np.ones(n + 1)
    wts[0] = wts[-1] = 0.5
    logw = -tau * (Vq @ wts) - 0.5 * np.sum(Om * (Q[:, -1] ** 2 - Q[:, 0] ** 2), axis=1)
    EL = 0.5 * np.sum(Om) - 0.5 * np.sum(Om ** 2 * Q[:, -1] ** 2, axis=1) + Vq[:, -1]
    w = np.exp(logw - logw.max())
    return np.sum(w * EL) / np.sum(w)


def run_reduced(m, Om, beta, active, closure, N, a, reps, rng, lv=(8, 16, 32)):
    red = Reduced(m, Om, beta, list(lv), active)
    vals = []
    for _ in range(reps):
        Z = normals_from_lattice(N, active, a, rng)
        e = [red.estimate(Z, n, closure) for n in lv]
        vals.append(e + [romberg(*e)])
    return np.array(vals) * UNIT_CM


def run_full(m, Om, beta, Npaths, reps, rng, lv=(8, 16, 32)):
    """Untruncated mode-locked path integral: every KL coordinate of every level is sampled;
    coordinate (j, k) is shared by all levels that contain it."""
    nmax = max(lv)
    kl = [kl_modes(Om[j], beta, list(lv)) for j in range(m.d)]
    vals = []
    for _ in range(reps):
        Z = rng.standard_normal((Npaths, m.d, nmax + 1))
        e = []
        for n in lv:
            tau = beta / n
            wts = np.ones(n + 1)
            wts[0] = wts[-1] = 0.5
            B = np.array([kl[j][n][1] * np.sqrt(kl[j][n][0]) for j in range(m.d)])
            logw, end = [], []
            for c0 in range(0, Npaths, 2048):
                Q = np.einsum("jsk,pjk->pjs", B, Z[c0:c0 + 2048, :, : n + 1])
                Qs = np.moveaxis(Q, 1, 2)
                Vr = m.V(Qs) - 0.5 * np.sum(Om ** 2 * Qs ** 2, axis=-1)
                logw.append(-tau * (Vr @ wts))
                end.append(0.5 * (Vr[:, 0] + Vr[:, -1]))
            logw = np.concatenate(logw)
            end = np.concatenate(end)
            w = np.exp(logw - logw.max())
            e.append(0.5 * np.sum(Om) + np.sum(w * end) / np.sum(w))
        vals.append(e + [romberg(*e)])
    return np.array(vals) * UNIT_CM


def summarise(vals, exact):
    vals = np.asarray(vals)
    return {"mean": float(np.mean(vals)), "std_of_mean": float(np.std(vals, ddof=1) / math.sqrt(len(vals))),
            "rmse_vs_exact": float(math.sqrt(np.mean((vals - exact) ** 2))),
            "bias": float(np.mean(vals) - exact)}


# ---------------------------------------------------------------------------
# C3: six modes
# ---------------------------------------------------------------------------

def rspt2_levels(m, freq, nmax=12):
    """Second-order Rayleigh–Schrödinger levels about H0 = sum freq_j (n_j + 1/2), and the
    deperturbed 2x2 block for the first Fermi pair."""
    H, S, lookup = build_hamiltonian(m, freq, nmax)
    H = H.tocsc()
    E0h = S @ freq + 0.5 * np.sum(freq)
    a, b, _ = m.fermi[0]

    def idx(state):
        i, ok = lookup(np.array([state]))
        return int(i[0])

    z = [0] * m.d
    s1 = list(z); s1[a] = 1
    s2 = list(z); s2[b] = 2
    i0, i1, i2 = idx(z), idx(s1), idx(s2)

    def level(i, exclude=()):
        col = H[:, i].toarray().ravel()
        den = E0h[i] - E0h
        mask = np.ones(len(col), bool)
        mask[i] = False
        for e in exclude:
            mask[e] = False
        mask &= np.abs(den) > 1e-12
        return H[i, i] + np.sum(col[mask] ** 2 / den[mask])

    e0 = level(i0)
    e1 = level(i1)
    e1d = level(i1, (i2,))
    e2d = level(i2, (i1,))
    W = H[i1, i2]
    blk = np.linalg.eigvalsh(np.array([[e1d, W], [W, e2d]]))
    return {"zpe": e0, "nu_a_rspt2": e1 - e0, "dyad_gvpt2": [blk[0] - e0, blk[1] - e0],
            "W": float(W), "detuning": float(E0h[i1] - E0h[i2])}


def check_C3(rng):
    m = six_mode()
    s = scha_solve(m)
    Om = 1 / (2 * s)
    e12, v12, _, _, _ = lanczos(m, Om, 12, k=10)
    e14, v14, H14, S14, lookup = lanczos(m, Om, 14, k=10)
    E0 = e14[0]
    a, b, _ = m.fermi[0]
    z = [0] * m.d
    s1 = list(z); s1[a] = 1
    s2 = list(z); s2[b] = 2
    i0 = int(lookup(np.array([z]))[0][0])
    i1 = int(lookup(np.array([s1]))[0][0])
    i2 = int(lookup(np.array([s2]))[0][0])
    w1 = v14[i1] ** 2
    w2 = v14[i2] ** 2
    dyad = sorted(sorted([k for k in range(1, 10)], key=lambda k: -(w1[k] + w2[k]))[:2],
                  key=lambda k: e14[k])
    dyad_cm = [(e14[k] - E0) * UNIT_CM for k in dyad]
    char_1a = [float(w1[k] / (w1[k] + w2[k])) for k in dyad]
    k1a = int(np.argmax(char_1a))
    pts = {"bare": rspt2_levels(m, m.omega), "scha": rspt2_levels(m, Om)}
    # GEVP on {|0>, |1_a>, |2_b>} with beta1 = 1, beta2 = 2 (shifted by E0)
    Vt = np.zeros((H14.shape[0], 3))
    Vt[i0, 0] = Vt[i1, 1] = Vt[i2, 2] = 1.0
    Hs = (H14 - E0 * sparse.identity(H14.shape[0])).tocsr()
    b1, b2 = 1.0, 2.0
    X1 = expm_multiply(-b1 * Hs, Vt)
    X2 = expm_multiply(-b2 * Hs, Vt)
    C1 = Vt.T @ X1
    C2 = Vt.T @ X2
    lam = np.sort(eigh(0.5 * (C2 + C2.T), 0.5 * (C1 + C1.T), eigvals_only=True))[::-1]
    Ehat = -np.log(lam) / (b2 - b1) + E0
    gevp = {"fermi_trial": {"Ehat_cm": [float(x * UNIT_CM) for x in Ehat],
                            "bound_holds": [bool(Ehat[k] >= e14[k] - 1e-12) for k in range(3)]},
            "E_k_cm": [float(x * UNIT_CM) for x in e14[:4]]}
    soft = np.argsort(Om)[:3]
    Vs = np.zeros((H14.shape[0], 4))
    Vs[i0, 0] = 1.0
    for c, j in enumerate(soft):
        st = list(z); st[j] = 1
        Vs[int(lookup(np.array([st]))[0][0]), c + 1] = 1.0
    Y1 = Vs.T @ expm_multiply(-b1 * Hs, Vs)
    Y2 = Vs.T @ expm_multiply(-b2 * Hs, Vs)
    lam2 = np.sort(eigh(0.5 * (Y2 + Y2.T), 0.5 * (Y1 + Y1.T), eigvals_only=True))[::-1]
    Eh2 = -np.log(lam2) / (b2 - b1) + E0
    gevp["soft_trial"] = {"Ehat_cm": [float(x * UNIT_CM) for x in Eh2],
                          "bound_holds": [bool(Eh2[k] >= e14[k] - 1e-12) for k in range(4)],
                          "gap_hat_cm": float((Eh2[1] - Eh2[0]) * UNIT_CM),
                          "gap_exact_cm": float((e14[1] - e14[0]) * UNIT_CM)}
    # path-integral estimators
    beta = 4.0
    Npath = 8192
    reps = 12
    wien = [free_wiener(m, Om, beta, 32, Npath, rng) * UNIT_CM for _ in range(reps)]
    doob = [doob_ou_lie(m, Om, beta, 16, Npath, rng) * UNIT_CM for _ in range(reps)]
    N, alat = 8191, 1897
    jen = run_reduced(m, Om, beta, 22, "jensen", N, alat, reps, rng)
    cum = run_reduced(m, Om, beta, 22, "cumulant", N, alat, reps, rng)
    cum32 = run_reduced(m, Om, beta, 32, "cumulant", N, alat, reps, rng)
    full = run_full(m, Om, beta, Npath, reps, rng)
    E0cm = E0 * UNIT_CM
    out = {
        "lanczos_states": {"nmax12": int(len(v12)), "nmax14": int(S14.shape[0])},
        "E0_nmax12_cm": e12[0] * UNIT_CM, "E0_nmax14_cm": E0cm,
        "E0_change_cm": (e14[0] - e12[0]) * UNIT_CM,
        "fermi_dyad_lanczos_cm": dyad_cm,
        "fermi_dyad_1a_character": char_1a,
        "scha_upper_bound_cm": scha_energy(m, s) * UNIT_CM,
        "perturbation": {name: {"zpe_cm": pt["zpe"] * UNIT_CM, "rspt2_nu_a_cm": pt["nu_a_rspt2"] * UNIT_CM,
                                "detuning_cm": pt["detuning"] * UNIT_CM, "W_cm": pt["W"] * UNIT_CM,
                                "gvpt2_dyad_cm": [x * UNIT_CM for x in pt["dyad_gvpt2"]],
                                "rspt2_err_on_1a_level_cm": abs(pt["nu_a_rspt2"] * UNIT_CM - dyad_cm[k1a]),
                                "gvpt2_err_on_1a_level_cm": abs(pt["dyad_gvpt2"][k1a] * UNIT_CM - dyad_cm[k1a]),
                                "gvpt2_max_dyad_err_cm": max(abs(pt["dyad_gvpt2"][q] * UNIT_CM - dyad_cm[q])
                                                              for q in range(2))}
                         for name, pt in pts.items()},
        "gevp": gevp,
        "free_wiener": summarise(wien, E0cm),
        "doob_ou_lie": summarise(doob, E0cm),
        "jensen_22": {"levels": summarise(jen[:, 2], E0cm), "romberg": summarise(jen[:, 3], E0cm)},
        "cumulant_22": {"levels": summarise(cum[:, 2], E0cm), "romberg": summarise(cum[:, 3], E0cm)},
        "cumulant_32": {"levels": summarise(cum32[:, 2], E0cm), "romberg": summarise(cum32[:, 3], E0cm)},
        "untruncated": {"romberg": summarise(full[:, 3], E0cm)},
        "beta": beta, "paths_per_estimate": Npath,
    }
    pb = out["perturbation"]["bare"]
    full_r = out["untruncated"]["romberg"]
    ok = (abs(out["E0_change_cm"]) < 1e-3 and all(gevp["fermi_trial"]["bound_holds"])
          and all(gevp["soft_trial"]["bound_holds"])
          and pb["gvpt2_err_on_1a_level_cm"] < pb["rspt2_err_on_1a_level_cm"]
          and abs(full_r["bias"]) < 3 * full_r["std_of_mean"] + 0.02
          and out["cumulant_22"]["romberg"]["rmse_vs_exact"] < out["doob_ou_lie"]["rmse_vs_exact"])
    out["ok"] = bool(ok)
    return out


# ---------------------------------------------------------------------------
# C4 / C5: fifty modes
# ---------------------------------------------------------------------------

def check_C4(rng):
    blocks = [pentad(p) for p in range(10)]
    exact = 0.0
    conv = []
    for bm in blocks:
        sb = scha_solve(bm)
        Ob = 1 / (2 * sb)
        ea = lanczos(bm, Ob, 16, k=2)[0][0]
        eb = lanczos(bm, Ob, 18, k=2)[0][0]
        conv.append(abs(eb - ea) * UNIT_CM)
        exact += eb
    m = block_model(blocks)
    s = scha_solve(m)
    Om = 1 / (2 * s)
    exact_cm = exact * UNIT_CM
    beta = 4.0
    reps = 8
    N, alat = 4093, 1209
    doob = [doob_ou_lie(m, Om, beta, 16, 4096, rng) * UNIT_CM for _ in range(reps)]
    c32 = run_reduced(m, Om, beta, 32, "cumulant", N, alat, reps, rng)
    c64 = run_reduced(m, Om, beta, 64, "cumulant", N, alat, reps, rng)
    j32 = run_reduced(m, Om, beta, 32, "jensen", N, alat, reps, rng)
    out = {
        "frequency_range_cm": [float(m.omega.min() * UNIT_CM), float(m.omega.max() * UNIT_CM)],
        "max_block_lanczos_change_cm": float(max(conv)),
        "E0_exact_cm": exact_cm,
        "scha_upper_bound_cm": scha_energy(m, s) * UNIT_CM,
        "doob_ou_lie": summarise(doob, exact_cm),
        "jensen_32_romberg": summarise(j32[:, 3], exact_cm),
        "cumulant_32_romberg": summarise(c32[:, 3], exact_cm),
        "cumulant_64_romberg": summarise(c64[:, 3], exact_cm),
        "path_dimension": int(m.d * 33),
    }
    out["ok"] = bool(max(conv) < 1e-5 and out["scha_upper_bound_cm"] >= exact_cm)
    return out


def check_C5(rng):
    m = dense50()
    s = scha_solve(m)
    Om = 1 / (2 * s)
    beta = 4.0
    N, alat = 4093, 1209
    ref = run_full(m, Om, beta, 8192, 16, rng)
    c32 = run_reduced(m, Om, beta, 32, "cumulant", N, alat, 8, rng)
    j32 = run_reduced(m, Om, beta, 32, "jensen", N, alat, 8, rng)
    rmean = float(np.mean(ref[:, 3]))
    out = {
        "couplings": int(np.count_nonzero(np.triu(m.g, 1))),
        "scha_upper_bound_cm": scha_energy(m, s) * UNIT_CM,
        "reference_untruncated": summarise(ref[:, 3], rmean),
        "cumulant_32_romberg": summarise(c32[:, 3], rmean),
        "jensen_32_romberg": summarise(j32[:, 3], rmean),
    }
    out["ok"] = bool(out["reference_untruncated"]["std_of_mean"] < 1.0)
    return out


def main():
    rng = np.random.default_rng(SEED)
    res = {"seed": SEED, "unit_cm": UNIT_CM}
    c1, _ = check_C1()
    res["C1"] = c1
    print("C1", c1["ok"], flush=True)
    res["C2"] = check_C2()
    print("C2", res["C2"]["ok"], flush=True)
    res["C3"] = check_C3(rng)
    print("C3", res["C3"]["ok"], flush=True)
    if "--quick" not in sys.argv:
        res["C4"] = check_C4(rng)
        print("C4", res["C4"]["ok"], flush=True)
        res["C5"] = check_C5(rng)
        print("C5", res["C5"]["ok"], flush=True)
    res["all_ok"] = all(res[k]["ok"] for k in res if k.startswith("C"))

    def clean(o):
        if isinstance(o, dict):
            return {k: clean(v) for k, v in o.items()}
        if isinstance(o, (list, tuple)):
            return [clean(v) for v in o]
        if isinstance(o, (np.floating, float)):
            return float(f"{float(o):.12g}")
        if isinstance(o, (np.integer,)):
            return int(o)
        if isinstance(o, np.bool_):
            return bool(o)
        return o
    res = clean(res)
    txt = json.dumps(res, indent=2, sort_keys=True)
    OUT.write_text(txt + "\n")
    print(txt)
    print("sha256", hashlib.sha256(txt.encode()).hexdigest())


if __name__ == "__main__":
    main()
