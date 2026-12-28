# Mode-locked Kac–Murdock–Szegő Romberg quadrature, self-consistent harmonic reference semigroups, and per-level variational bounds for coupled anharmonic oscillators

This repository holds a Lean 4 formalization (Lean v4.36.0, Mathlib v4.36.0) and a paper by Dmitry Serikov. The paper is `paper/kms_romberg_kl_and_scha_gevp_semigroups.pdf`.

The library has 173 public declarations in four modules. `AxiomAudit.lean` prints the axioms of each one, and every declaration depends at most on `propext`, `Classical.choice` and `Quot.sound`. The library contains no `sorry`, no `native_decide` and no extra axioms.

## Main results

The potential is `V(q) = Σ (½ω²q² + k q⁴) + ½ Σ_{i≠j} g_ij q_i² q_j² + Σ f_ab q_a q_b² + Σ v (1 − cos αq)`.

### 1. Coercivity and the SCHA reference (`SchaCoercivityUniquenessAndBrillouinDecoupling`)

- **Cubic Fermi pair.**
  - `½ω²q_a² + f q_a q_b² + k q_b⁴ ≥ 0` for all `q` iff `f² ≤ 2ω²k` (`pairPot_nonneg_iff`).
  - Strict quartic growth holds iff `f² < 2ω²k` (`pairPot_coercive_iff`).
- **Several branches.**
  - When mode `a` couples to `m` other modes, the potential is coercive iff `Σ f_ab²/(2ω²k_b) < 1` (`branchForm_pos_iff`).
  - Three branches with pairwise ratio ½ (sum 3/2) give `V = −(3/2)t⁴ → −∞` (`three_branch_unbounded`).
- **SCHA energy in variance coordinates.**
  - Existence of a minimiser when `ω² > 0` and all couplings are nonnegative (`exists_global_min`).
  - Gap equation `Ω² = ω² + 6k/Ω + Σ g_ij/Ω_i + vα² e^{−α²/(4Ω)}` (`grad_eq_zero_iff_gap`).
- **Uniqueness.**
  - The stationary point is unique if `6 diag(k) + G ⪰ 0` and `0 ≤ v ≤ e³α²/216` (`stationary_unique`).
  - Without torsion one mode always has a unique root, even when `ω² < 0` (`no_torsion_root_unique`).
- **Three stationary points.**
  - In a torsional example (`torsion_three_roots`).
  - In a two-mode example with `g > 6k` (`two_mode_three_roots`).
  - An asymmetric root forces `ω² < 0` and `g > 6k` (`asymmetric_root_needs_double_well`).
- **Brillouin decoupling.**
  - The residual potential has zero Gaussian mean.
  - The two-quantum Hermite element equals `2s_j ∂_j E`, so it vanishes exactly at stationary points (`hermite_decoupling_iff`, `brillouin_at_stationary`).

### 2. KMS covariance and the projective estimator (`DoobKmsToeplitzAndSymmetryProjectiveDecay`)

- **KMS matrix.** The matrix `C = ρ^{|s−s'|}/(2Ω)` has:
  - a tridiagonal inverse (`tri_mul_kms`);
  - the factorisation `T = BᵀDB` (`tri_eq_factor`);
  - determinant `(1−ρ²)ⁿ/(2Ω)ⁿ⁺¹` (`det_kms`);
  - positive definiteness (`kms_posDef`).
- **Pinned bridge.** The bridge pinned at both ends is not Toeplitz (`bridge_not_toeplitz`).
- **Projective estimator.**
  - `dE_proj/dβ = −Var ≤ 0` (`hasDerivAt_proj`).
  - Exponential decay with the gap, and the rate `E₂ − E₀` under parity selection (`proj_decay`, `parity_selected_decay`).

### 3. Romberg extrapolation and tail closures (`ModeLockedRombergCouplingAndCumulantDichotomy`)

- **Bias.** The bias identity for `(64E_τ − 20E_{2τ} + E_{4τ})/45`; the sixth-order residual is `+64 a₆ τ⁶` (`romberg_bias`, `romberg_sixth`).
- **Independent levels.**
  - `Var R = (4096 Var Y₃ + 400 Var Y₂ + Var Y₁)/2025`.
  - So `Var R ≥ 4497/2025 σ² > 2.22 σ²` (`romberg_var_indep_ge`).
- **Coupled levels.** `sd R ≤ sd Y₃ + (20/45)‖Y₂ − Y₃ − m₂‖ + (1/45)‖Y₁ − Y₃ − m₁‖` (`romberg_coupled`).
- **Debye–Waller.** The identity is proved from the Gaussian characteristic function (`debye_waller`).
- **Closures.**
  - The Jensen bound `e^{−E S} ≤ E e^{−S}` (`jensen_exp`).
  - Two-point laws show that the second-cumulant closure can overshoot or undershoot (`cumulant_overshoot`, `cumulant_undershoot`).

### 4. GEVP and the Fermi block (`HylleraasUndheimGevpAndDeperturbedGvpt2`)

- **Per-level bounds.** `Λ_k ≤ e^{−(β₂−β₁)E_k}`, so `Ê_k = −ln Λ_k/(β₂−β₁) ≥ E_k` (`gevp_level_bound`, `gevp_energy_bound`).
- **Gap differences.** They can be too small or too large (`gap_example_under`, `gap_example_over`).
- **Fermi pair.**
  - Second-order divergence at zero detuning (`rspt2_diverges`).
  - The 2×2 block: eigenvalues, trace, splitting `≥ 2|W|`, and a two-sided Taylor bracket (`fermi_charpoly`, `fermi_gap_ge`, `fermi_taylor`).

## Numerical stand

`scripts/verify_kms_romberg_scha_gevp.py` (seed 20261228, NumPy and SciPy) writes `scripts/kms_romberg_scha_gevp_verification.json`. It contains five check groups C1–C5 and the flag `all_ok`. The output is byte-reproducible.

The checks:
- **C1. SCHA roots, coercivity and Brillouin decoupling.**
  - Unique root under the hypotheses of `stationary_unique`.
  - Three roots in both counterexamples.
  - Gauss–Hermite decoupling residuals of order 1e-15.
  - The gap equation with half the constants is not stationary.
- **C2. One torsional mode.**
  - Deterministic transfer-operator values of the discretised path integral: the Trotter error is O(τ²), and the Romberg error at n = 32, 64, 128 is 4e-8 cm⁻¹.
  - Mode-locked levels reach correlation 0.996 between 16 and 32 slices, and Romberg reduces the variance (ratio 0.74).
  - Independent levels inflate the variance by 2.5.
- **C3. Six modes against 38 760-state Lanczos (E₀ = 1831.12676 cm⁻¹).**
  - The Fermi pair lies at 607.74 and 694.23 cm⁻¹.
  - Error on the 1_a level, in the bare basis: second-order perturbation theory is off by 86 cm⁻¹, the deperturbed block by 1.8 cm⁻¹.
  - Per-level GEVP bounds hold.
  - The cumulant-dressed Romberg estimate with 32 active coordinates has an RMSE of 0.094 cm⁻¹.
- **C4. Fifty modes in ten five-mode blocks.**
  - The exact energy comes from blockwise Lanczos.
  - The reduced runs are blind to the blocks.
  - Romberg with 32 active coordinates reaches an RMSE of 0.09–0.17 cm⁻¹.
- **C5. Fifty modes with all 1225 couplings.**
  - The untruncated mode-locked Romberg reference is used.
  - The truncation bias of the 32-coordinate estimate is 0.27 cm⁻¹.

Section 7 of the paper lists what is not proved and which stronger claims fail numerically.

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
python3 scripts/render_paper_inventory.py
```
