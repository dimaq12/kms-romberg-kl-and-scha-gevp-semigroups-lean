import Mathlib

/-!
# Cubic–quartic coercivity, the self-consistent harmonic energy, and Brillouin decoupling

* `pairPot_nonneg_iff`, `pairPot_coercive_iff`: the single Fermi pair
  `½ω²q_a² + f q_a q_b² + k q_b⁴` is nonnegative iff `f² ≤ 2ω²k`, and quartically coercive
  iff `f² < 2ω²k`.
* `branchForm_pos_iff`: the reduced form of one mode coupled to `m` branches is positive on
  the nonnegative orthant minus the origin iff `∑ f_b²/(2ω²k_b) < 1`.
* `three_branch_pairwise_nonneg`, `three_branch_unbounded`: every pair is coercive, yet the
  three-branch potential tends to `-∞`.
* `energy`, `grad`, `hasDerivAt_energy_update`: the Gaussian trial energy in variance
  coordinates `s_j = (2Ω_j)⁻¹` and its partial derivatives.
* `exists_global_min`, `minimizer_gap`: a global minimiser exists and solves the gap equation
  `Ω_j² = ω_j² + 6k_j/Ω_j + ∑_{i≠j} g_ij/Ω_i + v_j α_j² exp(-α_j²/(4Ω_j))`.
* `phi_strictMonoOn`, `stationary_unique`: uniqueness of the positive root when the quartic
  form is positive semidefinite and `0 ≤ v_j ≤ e³α_j²/216`.
* `no_torsion_root_unique`, `torsion_three_roots`, `two_mode_three_roots`,
  `asymmetric_root_forces`: one-mode double wells never split the root; torsion and a strong
  positive bi-quartic coupling do, and the latter requires `ω² < 0`.
* `potMean`, `hermiteResidual`, `potMean_residual_zero`, `hermite_decoupling_iff`: the
  zero-tadpole identity and the two-quantum Hermite decoupling, which is equivalent to
  stationarity.
-/

open Finset Real Filter Topology

namespace KmsRombergSchaGevp.Scha

noncomputable section

/-! ## Single Fermi pair -/

/-- `V(q_a,q_b) = ½ ω² q_a² + f q_a q_b² + k q_b⁴`. -/
def pairPot (w2 f k qa qb : ℝ) : ℝ := w2 / 2 * qa ^ 2 + f * qa * qb ^ 2 + k * qb ^ 4

theorem pairPot_complete_square (w2 f k qa qb : ℝ) (hw : w2 ≠ 0) :
    pairPot w2 f k qa qb =
      w2 / 2 * (qa + f / w2 * qb ^ 2) ^ 2 + (k - f ^ 2 / (2 * w2)) * qb ^ 4 := by
  unfold pairPot; field_simp; ring

theorem pairPot_nonneg_iff (w2 f k : ℝ) (hw : 0 < w2) :
    (∀ qa qb, 0 ≤ pairPot w2 f k qa qb) ↔ f ^ 2 ≤ 2 * w2 * k := by
  constructor
  · intro h
    have h1 := h (-f / w2) 1
    rw [pairPot_complete_square _ _ _ _ _ hw.ne'] at h1
    have h2 : (-f / w2 + f / w2 * (1:ℝ) ^ 2) = 0 := by ring
    rw [h2] at h1
    have h3 : 0 ≤ k - f ^ 2 / (2 * w2) := by nlinarith
    rw [sub_nonneg, div_le_iff₀ (by positivity)] at h3; linarith
  · intro h qa qb
    rw [pairPot_complete_square _ _ _ _ _ hw.ne']
    have h3 : 0 ≤ k - f ^ 2 / (2 * w2) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
    exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg h3 (by positivity))

theorem pairPot_coercive_iff (w2 f k : ℝ) (hw : 0 < w2) :
    (∃ c > 0, ∀ qa qb, c * qb ^ 4 ≤ pairPot w2 f k qa qb) ↔ f ^ 2 < 2 * w2 * k := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 := h (-f / w2) 1
    rw [pairPot_complete_square _ _ _ _ _ hw.ne'] at h1
    have h2 : (-f / w2 + f / w2 * (1:ℝ) ^ 2) = 0 := by ring
    rw [h2] at h1
    have h3 : 0 < k - f ^ 2 / (2 * w2) := by nlinarith
    rw [sub_pos, div_lt_iff₀ (by positivity)] at h3; linarith
  · intro h
    refine ⟨k - f ^ 2 / (2 * w2), ?_, fun qa qb => ?_⟩
    · show 0 < _
      rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith
    · rw [pairPot_complete_square _ _ _ _ _ hw.ne']
      have := mul_nonneg (show (0:ℝ) ≤ w2 / 2 by positivity) (sq_nonneg (qa + f / w2 * qb ^ 2))
      linarith

/-! ## One mode coupled to `m` branches -/

/-- The form obtained after minimising `½ω²q_a² + ∑ f_b q_a q_b² + ∑ k_b q_b⁴` over `q_a`,
written in `u_b = q_b²`. -/
def branchForm {m : ℕ} (w2 : ℝ) (f k u : Fin m → ℝ) : ℝ :=
  ∑ b, k b * u b ^ 2 - (∑ b, |f b| * u b) ^ 2 / (2 * w2)

/-- `∑ f_b² / (2 ω² k_b)`. -/
def branchRatio {m : ℕ} (w2 : ℝ) (f k : Fin m → ℝ) : ℝ := ∑ b, f b ^ 2 / (2 * w2 * k b)

theorem branchForm_pos_iff {m : ℕ} (w2 : ℝ) (f k : Fin m → ℝ) (hw : 0 < w2)
    (hk : ∀ b, 0 < k b) :
    (∀ u : Fin m → ℝ, (∀ b, 0 ≤ u b) → u ≠ 0 → 0 < branchForm w2 f k u) ↔
      branchRatio w2 f k < 1 := by
  constructor
  · intro h
    by_contra hR
    push Not at hR
    have hf : ∃ b, f b ≠ 0 := by
      by_contra hf
      push Not at hf
      have : branchRatio w2 f k = 0 := by simp [branchRatio, hf]
      linarith
    obtain ⟨b0, hb0⟩ := hf
    set u : Fin m → ℝ := fun b => |f b| / k b
    have hu0 : ∀ b, 0 ≤ u b := fun b => div_nonneg (abs_nonneg _) (hk b).le
    have hune : u ≠ 0 := by
      intro hu
      have := congrFun hu b0
      simp only [u, Pi.zero_apply, div_eq_zero_iff, abs_eq_zero] at this
      rcases this with h1 | h1
      · exact hb0 h1
      · exact (hk b0).ne' h1
    have hpos := h u hu0 hune
    set T := ∑ b, f b ^ 2 / k b
    have h1 : ∑ b, k b * u b ^ 2 = T := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [u]; rw [div_pow, sq_abs]; field_simp [(hk b).ne']
    have h2 : ∑ b, |f b| * u b = T := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [u]; rw [← mul_div_assoc, ← sq, sq_abs]
    have h3 : branchRatio w2 f k = T / (2 * w2) := by
      unfold branchRatio; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp [(hk b).ne']
    unfold branchForm at hpos
    rw [h1, h2] at hpos
    rw [h3, le_div_iff₀ (by positivity)] at hR
    have hT : 0 ≤ T := Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (hk b).le
    have : T - T ^ 2 / (2 * w2) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  · intro hR u hu hune
    unfold branchForm
    set S := ∑ b, k b * u b ^ 2
    have hS : 0 < S := by
      obtain ⟨b0, hb0⟩ : ∃ b, u b ≠ 0 := by
        by_contra hc; push Not at hc; exact hune (funext hc)
      have hle : k b0 * u b0 ^ 2 ≤ S :=
        Finset.single_le_sum (f := fun b => k b * u b ^ 2)
          (fun b _ => mul_nonneg (hk b).le (sq_nonneg _)) (Finset.mem_univ b0)
      have : 0 < k b0 * u b0 ^ 2 := mul_pos (hk b0) (by positivity)
      linarith
    have hCS : (∑ b, |f b| * u b) ^ 2 ≤ (∑ b, f b ^ 2 / k b) * S := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => |f b| / Real.sqrt (k b))
        (fun b => Real.sqrt (k b) * u b)
      have e1 : ∀ b, |f b| / Real.sqrt (k b) * (Real.sqrt (k b) * u b) = |f b| * u b := by
        intro b
        have : Real.sqrt (k b) ≠ 0 := (Real.sqrt_pos.2 (hk b)).ne'
        field_simp
      have e2 : ∀ b, (|f b| / Real.sqrt (k b)) ^ 2 = f b ^ 2 / k b := by
        intro b; rw [div_pow, sq_abs, Real.sq_sqrt (hk b).le]
      have e3 : ∀ b, (Real.sqrt (k b) * u b) ^ 2 = k b * u b ^ 2 := by
        intro b; rw [mul_pow, Real.sq_sqrt (hk b).le]
      simp only [e1, e2, e3] at this
      exact this
    have hR' : ∑ b, f b ^ 2 / k b = 2 * w2 * branchRatio w2 f k := by
      unfold branchRatio; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp [(hk b).ne']
    rw [hR'] at hCS
    have : (∑ b, |f b| * u b) ^ 2 / (2 * w2) ≤ branchRatio w2 f k * S := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith

/-- The potential of one mode `q_a` coupled to three branches with `ω² = f_b = k_b = 1`. -/
def threeBranchPot (qa q1 q2 q3 : ℝ) : ℝ :=
  1 / 2 * qa ^ 2 + qa * q1 ^ 2 + qa * q2 ^ 2 + qa * q3 ^ 2 + q1 ^ 4 + q2 ^ 4 + q3 ^ 4

theorem three_branch_pairwise_nonneg (qa qb : ℝ) : 0 ≤ pairPot 1 1 1 qa qb :=
  (pairPot_nonneg_iff 1 1 1 one_pos).2 (by norm_num) qa qb

theorem three_branch_pair_ratio : (1:ℝ) ^ 2 / (2 * 1 * 1) = 1 / 2 := by norm_num

theorem three_branch_ratio :
    branchRatio 1 (fun _ : Fin 3 => (1:ℝ)) (fun _ => 1) = 3 / 2 := by
  simp [branchRatio]; norm_num

theorem threeBranchPot_ray (t : ℝ) : threeBranchPot (-3 * t ^ 2) t t t = -(3 / 2) * t ^ 4 := by
  unfold threeBranchPot; ring

theorem three_branch_unbounded :
    Tendsto (fun t : ℝ => threeBranchPot (-3 * t ^ 2) t t t) atTop atBot := by
  simp only [threeBranchPot_ray]
  exact Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_pow_atTop (by norm_num))

/-! ## The Gaussian trial energy in variance coordinates -/

/-- Parameters: `w2 = ω²` (any sign), quartic `k`, bi-quartic `g` (diagonal ignored),
torsion height `v` and `a2 = α²`. -/
structure Model (d : ℕ) where
  w2 : Fin d → ℝ
  k : Fin d → ℝ
  g : Fin d → Fin d → ℝ
  v : Fin d → ℝ
  a2 : Fin d → ℝ

variable {d : ℕ}

/-- Off-diagonal bi-quartic couplings. -/
def G (M : Model d) (i j : Fin d) : ℝ := if i = j then 0 else M.g i j

/-- One-mode part of the energy. -/
def h1 (w2 k v a y : ℝ) : ℝ := (8 * y)⁻¹ + w2 / 2 * y + 3 * k * y ^ 2 + v * (1 - exp (-a * y / 2))

/-- Its derivative. -/
def h1' (w2 k v a y : ℝ) : ℝ := -(8 * y ^ 2)⁻¹ + w2 / 2 + 6 * k * y + v * a / 2 * exp (-a * y / 2)

/-- `E(s) = ∑_j (1/(8s_j) + ½ω_j² s_j + 3k_j s_j² + v_j(1 - e^{-α_j² s_j/2})) + ½∑_{i≠j} g_ij s_i s_j`,
the expectation of `H` in the Gaussian with variances `s_j = (2Ω_j)⁻¹`. -/
def energy (M : Model d) (s : Fin d → ℝ) : ℝ :=
  ∑ j, h1 (M.w2 j) (M.k j) (M.v j) (M.a2 j) (s j) + 1 / 2 * ∑ i, ∑ j, G M i j * s i * s j

/-- `∂E/∂s_j`. -/
def grad (M : Model d) (s : Fin d → ℝ) (j : Fin d) : ℝ :=
  h1' (M.w2 j) (M.k j) (M.v j) (M.a2 j) (s j) + ∑ i, G M i j * s i

theorem hasDerivAt_h1 (w2 k v a y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (h1 w2 k v a) (h1' w2 k v a y) y := by
  have e1 : HasDerivAt (fun y : ℝ => (8 * y)⁻¹) (-(8 * y ^ 2)⁻¹) y := by
    have h8 : (8:ℝ) * y ≠ 0 := mul_ne_zero (by norm_num) hy
    have := (hasDerivAt_inv h8).comp y ((hasDerivAt_id y).const_mul 8)
    exact this.congr_deriv (by simp only [mul_one]; field_simp)
  have e2 : HasDerivAt (fun y : ℝ => w2 / 2 * y) (w2 / 2) y := by
    simpa using (hasDerivAt_id y).const_mul (w2 / 2)
  have e3 : HasDerivAt (fun y : ℝ => 3 * k * y ^ 2) (6 * k * y) y := by
    convert (hasDerivAt_pow 2 y).const_mul (3 * k) using 1; ring
  have e4 : HasDerivAt (fun y : ℝ => v * (1 - exp (-a * y / 2))) (v * a / 2 * exp (-a * y / 2)) y := by
    have hl : HasDerivAt (fun y : ℝ => -a * y / 2) (-a / 2) y := by
      convert (hasDerivAt_id' y).const_mul (-a / 2) using 1 <;> first | (funext x; ring) | ring
    convert ((hasDerivAt_const y (1:ℝ)).sub hl.exp).const_mul v using 1; ring
  exact ((e1.add e2).add e3).add e4

theorem hasDerivAt_update_apply (s : Fin d → ℝ) (j l : Fin d) :
    HasDerivAt (fun x => Function.update s j x l) (if l = j then 1 else 0) (s j) := by
  by_cases h : l = j
  · subst h; simpa using hasDerivAt_id' (s l)
  · rw [if_neg h]; simp only [Function.update_of_ne h]; exact hasDerivAt_const _ _

/-- The partial derivative of the energy along `s_j` is `grad M s j`. -/
theorem hasDerivAt_energy_update (M : Model d) (hsym : ∀ i j, M.g i j = M.g j i)
    (s : Fin d → ℝ) (hs : ∀ l, s l ≠ 0) (j : Fin d) :
    HasDerivAt (fun x => energy M (Function.update s j x)) (grad M s j) (s j) := by
  have hT : ∀ l ∈ (univ : Finset (Fin d)),
      HasDerivAt (fun x => h1 (M.w2 l) (M.k l) (M.v l) (M.a2 l) (Function.update s j x l))
        (h1' (M.w2 l) (M.k l) (M.v l) (M.a2 l) (s l) * (if l = j then 1 else 0)) (s j) := by
    intro l _
    have hc := hasDerivAt_h1 (M.w2 l) (M.k l) (M.v l) (M.a2 l) (s l) (hs l)
    have hu := hasDerivAt_update_apply s j l
    rw [← Function.update_eq_self j s] at hc
    have := (show HasDerivAt (h1 (M.w2 l) (M.k l) (M.v l) (M.a2 l))
      (h1' (M.w2 l) (M.k l) (M.v l) (M.a2 l) (s l)) (Function.update s j (s j) l) by
        simpa using hasDerivAt_h1 (M.w2 l) (M.k l) (M.v l) (M.a2 l) (s l) (hs l)).comp (s j) hu
    exact this
  have hC : ∀ i ∈ (univ : Finset (Fin d)), HasDerivAt
      (fun x => ∑ l, G M i l * Function.update s j x i * Function.update s j x l)
      (∑ l, G M i l * ((if i = j then 1 else 0) * s l + s i * (if l = j then 1 else 0))) (s j) := by
    intro i _
    refine HasDerivAt.fun_sum fun l _ => ?_
    have h := ((hasDerivAt_update_apply s j i).const_mul (G M i l)).mul (hasDerivAt_update_apply s j l)
    simp only [Function.update_eq_self] at h
    convert h using 1; ring
  have hE := (HasDerivAt.fun_sum hT).add ((HasDerivAt.fun_sum hC).const_mul (1 / 2 : ℝ))
  have hsymG : ∀ l, G M j l = G M l j := by
    intro l; unfold G; by_cases h : j = l
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), hsym]
  have k1 : ∑ l ∈ univ, h1' (M.w2 l) (M.k l) (M.v l) (M.a2 l) (s l) * (if l = j then 1 else 0) =
      h1' (M.w2 j) (M.k j) (M.v j) (M.a2 j) (s j) := by
    simp [mul_ite]
  have k2 : ∑ i ∈ univ, ∑ l, G M i l * ((if i = j then 1 else 0) * s l + s i * (if l = j then 1 else 0))
      = 2 * ∑ i, G M i j * s i := by
    have pt : ∀ i l, G M i l * ((if i = j then 1 else 0) * s l + s i * (if l = j then 1 else 0)) =
        (if i = j then G M i l * s l else 0) + (if l = j then G M i l * s i else 0) := by
      intro i l; split_ifs <;> ring
    simp only [pt, Finset.sum_add_distrib]
    have a1 : ∑ i, ∑ l, (if i = j then G M i l * s l else 0) = ∑ l, G M l j * s l := by
      rw [Finset.sum_comm]; simp [Finset.sum_ite_eq', hsymG]
    have a2 : ∑ i, ∑ l, (if l = j then G M i l * s i else 0) = ∑ i, G M i j * s i := by
      simp [Finset.sum_ite_eq']
    rw [a1, a2]; ring
  refine hE.congr_deriv ?_
  rw [k1, k2]; unfold grad; ring

/-! ## Existence of a global minimiser and the gap equation -/

theorem h1_nonneg_parts (w2 k v a y : ℝ) (hy : 0 < y) (hk : 0 ≤ k) (hv : 0 ≤ v) (ha : 0 ≤ a) :
    (8 * y)⁻¹ + w2 / 2 * y ≤ h1 w2 k v a y := by
  unfold h1
  have h1 : 0 ≤ 3 * k * y ^ 2 := by positivity
  have h2 : exp (-a * y / 2) ≤ 1 := by
    rw [exp_le_one_iff]; nlinarith
  have h3 : 0 ≤ v * (1 - exp (-a * y / 2)) := mul_nonneg hv (by linarith)
  linarith

theorem energy_ge_term (M : Model d) (hw : ∀ j, 0 < M.w2 j) (hk : ∀ j, 0 ≤ M.k j)
    (hg : ∀ i j, 0 ≤ M.g i j) (hv : ∀ j, 0 ≤ M.v j) (ha : ∀ j, 0 ≤ M.a2 j)
    (t : Fin d → ℝ) (ht : ∀ j, 0 < t j) (j : Fin d) :
    (8 * t j)⁻¹ + M.w2 j / 2 * t j ≤ energy M t := by
  unfold energy
  have hterm : ∀ l, 0 ≤ h1 (M.w2 l) (M.k l) (M.v l) (M.a2 l) (t l) := by
    intro l
    have := h1_nonneg_parts (M.w2 l) (M.k l) (M.v l) (M.a2 l) (t l) (ht l) (hk l) (hv l) (ha l)
    have : 0 ≤ (8 * t l)⁻¹ + M.w2 l / 2 * t l := by
      have := ht l; have := hw l; positivity
    linarith
  have hsum : h1 (M.w2 j) (M.k j) (M.v j) (M.a2 j) (t j) ≤
      ∑ l, h1 (M.w2 l) (M.k l) (M.v l) (M.a2 l) (t l) :=
    Finset.single_le_sum (f := fun l => h1 (M.w2 l) (M.k l) (M.v l) (M.a2 l) (t l))
      (fun l _ => hterm l) (Finset.mem_univ j)
  have hcoup : 0 ≤ 1 / 2 * ∑ i, ∑ l, G M i l * t i * t l := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => ?_)
    unfold G; split_ifs
    · simp
    · have := hg i l; have := ht i; have := ht l; positivity
  have := h1_nonneg_parts (M.w2 j) (M.k j) (M.v j) (M.a2 j) (t j) (ht j) (hk j) (hv j) (ha j)
  linarith

theorem continuousOn_energy (M : Model d) (K : Set (Fin d → ℝ)) (hK : ∀ t ∈ K, ∀ j, t j ≠ 0) :
    ContinuousOn (energy M) K := by
  have hh : ∀ j, ContinuousOn (fun t : Fin d → ℝ => h1 (M.w2 j) (M.k j) (M.v j) (M.a2 j) (t j)) K := by
    intro j
    have cj : Continuous (fun t : Fin d → ℝ => t j) := continuous_apply j
    have c1 : ContinuousOn (fun t : Fin d → ℝ => (8 * t j)⁻¹) K :=
      ((continuous_const.mul cj).continuousOn).inv₀ fun t ht => mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) (hK t ht j)
    have c2 : Continuous (fun t : Fin d → ℝ => M.w2 j / 2 * t j) := continuous_const.mul cj
    have c3 : Continuous (fun t : Fin d → ℝ => 3 * M.k j * t j ^ 2) := continuous_const.mul (cj.pow 2)
    have c4 : Continuous (fun t : Fin d → ℝ => M.v j * (1 - exp (-M.a2 j * t j / 2))) :=
      continuous_const.mul (continuous_const.sub
        (Real.continuous_exp.comp ((continuous_const.mul cj).div_const 2)))
    exact ((c1.add c2.continuousOn).add c3.continuousOn).add c4.continuousOn
  have hc0 : Continuous (fun t : Fin d → ℝ => ∑ i, ∑ l, G M i l * t i * t l) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ => ?_
    exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply l)
  have hc : Continuous (fun t : Fin d → ℝ => 1 / 2 * ∑ i, ∑ l, G M i l * t i * t l) :=
    continuous_const.mul hc0
  exact (continuousOn_finsetSum _ fun j _ => hh j).add hc.continuousOn

/-- Coercivity: with `ω² > 0` and nonnegative anharmonic coefficients, the energy attains a
global minimum on the open positive orthant. -/
theorem exists_global_min (M : Model d) (hw : ∀ j, 0 < M.w2 j) (hk : ∀ j, 0 ≤ M.k j)
    (hg : ∀ i j, 0 ≤ M.g i j) (hv : ∀ j, 0 ≤ M.v j) (ha : ∀ j, 0 ≤ M.a2 j) :
    ∃ s : Fin d → ℝ, (∀ j, 0 < s j) ∧
      ∀ t : Fin d → ℝ, (∀ j, 0 < t j) → energy M s ≤ energy M t := by
  set one : Fin d → ℝ := fun _ => 1
  set M0 := energy M one
  have hM0 : 0 ≤ M0 := by
    rcases isEmpty_or_nonempty (Fin d) with h | ⟨⟨j⟩⟩
    · simp only [M0, energy, Finset.univ_eq_empty, Finset.sum_empty]; norm_num
    · have := energy_ge_term M hw hk hg hv ha one (fun _ => one_pos) j
      have h2 : 0 < (8 * (1:ℝ))⁻¹ + M.w2 j / 2 * 1 := by have := hw j; positivity
      exact le_trans h2.le this
  set ε : ℝ := 1 / (8 * (M0 + 1))
  set R : ℝ := 1 + ∑ j, 2 * (M0 + 1) / M.w2 j
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hRj : ∀ j, 2 * (M0 + 1) / M.w2 j ≤ R := by
    intro j
    have := Finset.single_le_sum (f := fun j => 2 * (M0 + 1) / M.w2 j)
      (fun l _ => by have := hw l; positivity) (Finset.mem_univ j)
    linarith
  have hR1 : 1 ≤ R := by
    have : 0 ≤ ∑ j, 2 * (M0 + 1) / M.w2 j :=
      Finset.sum_nonneg fun l _ => by have := hw l; positivity
    linarith
  set K : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc ε R
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hone : one ∈ K := fun j _ => ⟨hε1, hR1⟩
  have hKpos : ∀ t ∈ K, ∀ j, 0 < t j := fun t ht j => lt_of_lt_of_le hε (ht j trivial).1
  obtain ⟨s, hsK, hmin⟩ := hKc.exists_isMinOn ⟨one, hone⟩
    (continuousOn_energy M K fun t ht j => (hKpos t ht j).ne')
  refine ⟨s, hKpos s hsK, fun t ht => ?_⟩
  by_cases htK : t ∈ K
  · exact hmin htK
  · have hs1 : energy M s ≤ M0 := hmin hone
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, not_forall,
      not_and_or, not_le] at htK
    obtain ⟨j, hj | hj⟩ := htK
    · have hb := energy_ge_term M hw hk hg hv ha t ht j
      have h8 : M0 + 1 < (8 * t j)⁻¹ := by
        have htj := ht j
        rw [lt_inv_comm₀ (by positivity) (by positivity)]
        calc 8 * t j < 8 * ε := by linarith
          _ = (M0 + 1)⁻¹ := by simp only [ε]; field_simp
      have : 0 ≤ M.w2 j / 2 * t j := by have := hw j; have := ht j; positivity
      linarith
    · have hb := energy_ge_term M hw hk hg hv ha t ht j
      have hwj := hw j
      have h2 : M0 + 1 < M.w2 j / 2 * t j := by
        have : 2 * (M0 + 1) / M.w2 j < t j := lt_of_le_of_lt (hRj j) hj
        rw [div_lt_iff₀ hwj] at this; linarith
      have : 0 ≤ (8 * t j)⁻¹ := by have := ht j; positivity
      linarith

/-- The SCHA gap equation in frequency form. -/
def GapEq (M : Model d) (Om : Fin d → ℝ) (j : Fin d) : Prop :=
  Om j ^ 2 = M.w2 j + 6 * M.k j / Om j + ∑ i, G M i j / Om i +
    M.v j * M.a2 j * exp (-M.a2 j / (4 * Om j))

theorem grad_eq_zero_iff_gap (M : Model d) (s : Fin d → ℝ) (hs : ∀ l, 0 < s l) (j : Fin d) :
    grad M s j = 0 ↔ GapEq M (fun i => (2 * s i)⁻¹) j := by
  unfold grad h1' GapEq
  have hsj := hs j
  have e1 : ∀ i, G M i j / (2 * s i)⁻¹ = 2 * (G M i j * s i) := by
    intro i; rw [div_inv_eq_mul]; ring
  have e2 : -M.a2 j / (4 * (2 * s j)⁻¹) = -M.a2 j * s j / 2 := by field_simp; ring
  simp only [e1, e2, ← Finset.mul_sum]
  rw [div_inv_eq_mul, inv_pow]
  constructor
  · intro h
    have : (8 * s j ^ 2)⁻¹ = M.w2 j / 2 + 6 * M.k j * s j + ∑ i, G M i j * s i +
        M.v j * M.a2 j / 2 * exp (-M.a2 j * s j / 2) := by linarith
    field_simp at this ⊢
    linarith
  · intro h
    have : ((2 * s j) ^ 2)⁻¹ * (1 / 2) = (8 * s j ^ 2)⁻¹ := by field_simp; ring
    have h' : (8 * s j ^ 2)⁻¹ = M.w2 j / 2 + 6 * M.k j * s j + ∑ i, G M i j * s i +
        M.v j * M.a2 j / 2 * exp (-M.a2 j * s j / 2) := by
      rw [← this, h]; ring
    linarith

/-- A global minimiser solves the gap equation in every mode. -/
theorem minimizer_gap (M : Model d) (hsym : ∀ i j, M.g i j = M.g j i)
    (hw : ∀ j, 0 < M.w2 j) (hk : ∀ j, 0 ≤ M.k j)
    (hg : ∀ i j, 0 ≤ M.g i j) (hv : ∀ j, 0 ≤ M.v j) (ha : ∀ j, 0 ≤ M.a2 j) :
    ∃ s : Fin d → ℝ, (∀ j, 0 < s j) ∧
      (∀ t : Fin d → ℝ, (∀ j, 0 < t j) → energy M s ≤ energy M t) ∧
      ∀ j, grad M s j = 0 ∧ GapEq M (fun i => (2 * s i)⁻¹) j := by
  obtain ⟨s, hs, hmin⟩ := exists_global_min M hw hk hg hv ha
  have hz : ∀ j, grad M s j = 0 := by
    intro j
    have hloc : IsLocalMin (fun x => energy M (Function.update s j x)) (s j) := by
      filter_upwards [Ioi_mem_nhds (hs j)] with x hx
      simp only [Function.update_eq_self]
      apply hmin
      intro l
      by_cases h : l = j
      · subst h; simpa using hx
      · rw [Function.update_of_ne h]; exact hs l
    exact hloc.hasDerivAt_eq_zero (hasDerivAt_energy_update M hsym s (fun l => (hs l).ne') j)
  exact ⟨s, hs, hmin, fun j => ⟨hz j, (grad_eq_zero_iff_gap M s hs j).1 (hz j)⟩⟩

/-! ## Uniqueness under semidefinite quartic coupling and weak torsion -/

/-- The one-mode non-polynomial part of the gradient. -/
def phi (v a y : ℝ) : ℝ := -(8 * y ^ 2)⁻¹ + v * a / 2 * exp (-a * y / 2)

/-- Its derivative. -/
def phi' (v a y : ℝ) : ℝ := (4 * y ^ 3)⁻¹ - v * a ^ 2 / 4 * exp (-a * y / 2)

theorem hasDerivAt_phi (v a y : ℝ) (hy : y ≠ 0) : HasDerivAt (phi v a) (phi' v a y) y := by
  have e1 : HasDerivAt (fun y : ℝ => -(8 * y ^ 2)⁻¹) ((4 * y ^ 3)⁻¹) y := by
    have := (((hasDerivAt_pow 2 y).const_mul 8).inv (by positivity)).neg
    convert this using 1; field_simp; ring
  have hl : HasDerivAt (fun y : ℝ => -a * y / 2) (-a / 2) y := by
    convert (hasDerivAt_id' y).const_mul (-a / 2) using 1 <;> first | (funext x; ring) | ring
  have e2 := hl.exp.const_mul (v * a / 2)
  exact (e1.add e2).congr_deriv (by unfold phi'; ring)

/-- `y · e^{1-y} ≤ 1`, strictly unless `y = 1`. -/
theorem mul_exp_one_sub_le (y : ℝ) (hy : 0 < y) : y * exp (1 - y) ≤ 1 := by
  have := add_one_le_exp (y - 1)
  have h : exp (1 - y) * exp (y - 1) = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (1 - y)]

theorem mul_exp_one_sub_lt (y : ℝ) (hy : 0 < y) (h1 : y ≠ 1) : y * exp (1 - y) < 1 := by
  have := add_one_lt_exp (sub_ne_zero.2 h1)
  have h : exp (1 - y) * exp (y - 1) = 1 := by rw [← exp_add]; simp
  nlinarith [exp_pos (1 - y)]

theorem phi'_nonneg_aux (v a y : ℝ) (hy : 0 < y) (hvb : v ≤ exp 3 * a / 216) :
    v * a ^ 2 * y ^ 3 * exp (-a * y / 2) ≤ (a * y / 6 * exp (1 - a * y / 6)) ^ 3 := by
  have hrhs : (a * y / 6 * exp (1 - a * y / 6)) ^ 3 = exp 3 * a / 216 * a ^ 2 * y ^ 3 *
      exp (-a * y / 2) := by
    rw [mul_pow, ← exp_nat_mul]
    have : exp 3 * exp (-a * y / 2) = exp ((3:ℕ) * (1 - a * y / 6)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [← this]; ring
  rw [hrhs]
  have : 0 ≤ a ^ 2 * y ^ 3 * exp (-a * y / 2) := by positivity
  nlinarith

theorem phi'_pos (v a y : ℝ) (hy : 0 < y) (_hv0 : 0 ≤ v) (hvb : v ≤ exp 3 * a / 216)
    (ha : 0 ≤ a) (hc : y ≠ 6 / a) : 0 < phi' v a y := by
  unfold phi'
  have key : v * a ^ 2 * y ^ 3 * exp (-a * y / 2) < 1 := by
    rcases ha.eq_or_lt with h0 | hpos
    · subst h0; simp
    · have hz : 0 < a * y / 6 := by positivity
      have hne : a * y / 6 ≠ 1 := by
        intro h; apply hc; field_simp at h ⊢; linarith
      have h1 := mul_exp_one_sub_lt (a * y / 6) hz hne
      have h2 := phi'_nonneg_aux v a y hy hvb
      have h3 : (a * y / 6 * exp (1 - a * y / 6)) ^ 3 < 1 := by
        have h0 : 0 ≤ a * y / 6 * exp (1 - a * y / 6) := by positivity
        calc (a * y / 6 * exp (1 - a * y / 6)) ^ 3 < 1 ^ 3 :=
              pow_lt_pow_left₀ h1 h0 (by norm_num)
          _ = 1 := by norm_num
      linarith
  have hy3 : 0 < y ^ 3 := by positivity
  rw [sub_pos, inv_eq_one_div, lt_div_iff₀ (by positivity)]
  nlinarith


theorem phi_strictMonoOn (v a : ℝ) (hv0 : 0 ≤ v) (hvb : v ≤ exp 3 * a / 216) (ha : 0 ≤ a) :
    StrictMonoOn (phi v a) (Set.Ioi 0) := by
  set c := 6 / a
  have hd : ∀ x, 0 < x → HasDerivAt (phi v a) (phi' v a x) x :=
    fun x hx => hasDerivAt_phi v a x hx.ne'
  have hcont : ∀ S ⊆ Set.Ioi (0:ℝ), ContinuousOn (phi v a) S :=
    fun S hS x hx => (hd x (hS hx)).continuousAt.continuousWithinAt
  have m1 : StrictMonoOn (phi v a) (Set.Ioc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 c) (hcont _ fun x hx => hx.1)
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hd x hx.1).deriv]
    exact phi'_pos v a x hx.1 hv0 hvb ha (ne_of_lt hx.2)
  have m2 : StrictMonoOn (phi v a) (Set.Ici c ∩ Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos ((convex_Ici c).inter (convex_Ioi 0))
      (hcont _ fun x hx => hx.2)
    intro x hx
    rw [interior_inter, interior_Ici, interior_Ioi] at hx
    rw [(hd x hx.2).deriv]
    exact phi'_pos v a x hx.2 hv0 hvb ha (ne_of_gt hx.1)
  intro x hx y hy hxy
  by_cases h1 : y ≤ c
  · exact m1 ⟨hx, hxy.le.trans h1⟩ ⟨hy, h1⟩ hxy
  by_cases h2 : c ≤ x
  · exact m2 ⟨h2, hx⟩ ⟨h2.trans hxy.le, hy⟩ hxy
  push Not at h1 h2
  have hc0 : 0 < c := lt_trans (Set.mem_Ioi.1 hx) h2
  exact lt_trans (m1 ⟨hx, h2.le⟩ (Set.right_mem_Ioc.2 hc0) h2)
    (m2 ⟨Set.mem_Ici.2 le_rfl, hc0⟩ ⟨h1.le, hy⟩ h1)

theorem mul_sub_pos_of_strictMonoOn {f : ℝ → ℝ} {S : Set ℝ} (hf : StrictMonoOn f S) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : 0 < (f x - f y) * (x - y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have := hf hx hy h; nlinarith
  · have := hf hy hx h; nlinarith

theorem mul_sub_nonneg_of_strictMonoOn {f : ℝ → ℝ} {S : Set ℝ} (hf : StrictMonoOn f S) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ (f x - f y) * (x - y) := by
  by_cases h : x = y
  · subst h; simp
  · exact (mul_sub_pos_of_strictMonoOn hf hx hy h).le

theorem h1'_eq (w2 k v a y : ℝ) : h1' w2 k v a y = phi v a y + w2 / 2 + 6 * k * y := by
  unfold h1' phi; ring

/-- Uniqueness: if the quartic form `∑ 6k_j x_j² + ∑_{i≠j} g_ij x_i x_j` is positive
semidefinite and `0 ≤ v_j ≤ e³ α_j² / 216`, the stationary point in the positive orthant is
unique. -/
theorem stationary_unique (M : Model d)
    (hQ : ∀ x : Fin d → ℝ, 0 ≤ ∑ j, 6 * M.k j * x j ^ 2 + ∑ i, ∑ j, G M i j * x i * x j)
    (hv0 : ∀ j, 0 ≤ M.v j) (hvb : ∀ j, M.v j ≤ exp 3 * M.a2 j / 216) (ha : ∀ j, 0 ≤ M.a2 j)
    (s t : Fin d → ℝ) (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hgs : ∀ j, grad M s j = 0) (hgt : ∀ j, grad M t j = 0) : s = t := by
  set x : Fin d → ℝ := fun j => s j - t j
  set P : Fin d → ℝ := fun j =>
    (phi (M.v j) (M.a2 j) (s j) - phi (M.v j) (M.a2 j) (t j)) * x j
  have hrow : ∀ j, (grad M s j - grad M t j) * x j =
      P j + 6 * M.k j * x j ^ 2 + ∑ i, G M i j * x i * x j := by
    intro j
    simp only [grad, h1'_eq, P, x]
    have hs' : ∑ i, G M i j * (s i - t i) * (s j - t j) =
        (∑ i, G M i j * s i - ∑ i, G M i j * t i) * (s j - t j) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs']; ring
  have hsum : ∑ j, P j + (∑ j, 6 * M.k j * x j ^ 2 + ∑ i, ∑ j, G M i j * x i * x j) = 0 := by
    have h0 : ∑ j, (grad M s j - grad M t j) * x j = 0 := by simp [hgs, hgt]
    rw [Finset.sum_congr rfl fun j _ => hrow j] at h0
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
    rw [Finset.sum_comm (f := fun i j => G M i j * x i * x j)]
    linarith
  have hP : ∀ j, 0 ≤ P j := fun j =>
    mul_sub_nonneg_of_strictMonoOn (phi_strictMonoOn _ _ (hv0 j) (hvb j) (ha j)) (hs j) (ht j)
  have hPs : 0 ≤ ∑ j, P j := Finset.sum_nonneg fun j _ => hP j
  have hP0 : ∑ j, P j = 0 := by linarith [hQ x]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => hP j] at hP0
  funext j
  by_contra hne
  have := mul_sub_pos_of_strictMonoOn (phi_strictMonoOn _ _ (hv0 j) (hvb j) (ha j)) (hs j) (ht j) hne
  have h0 := hP0 j (Finset.mem_univ j)
  simp only [P, x] at h0
  linarith

/-! ## Non-uniqueness and its limits -/

theorem grad_fin_one (M : Model 1) (s : Fin 1 → ℝ) :
    grad M s 0 = h1' (M.w2 0) (M.k 0) (M.v 0) (M.a2 0) (s 0) := by
  simp [grad, G]

/-- Without torsion a single mode has at most one positive root, for every sign of `ω²`:
a one-mode double well never splits the self-consistent root. -/
theorem no_torsion_root_unique (w2 k a : ℝ) (hk : 0 ≤ k) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h1s : h1' w2 k 0 a s = 0) (h1t : h1' w2 k 0 a t = 0) : s = t := by
  have mono : ∀ x y : ℝ, 0 < x → x < y → h1' w2 k 0 a x < h1' w2 k 0 a y := by
    intro x y hx hxy
    unfold h1'
    have hy : 0 < y := lt_trans hx hxy
    have : (8 * y ^ 2)⁻¹ < (8 * x ^ 2)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      have : x ^ 2 < y ^ 2 := pow_lt_pow_left₀ hxy hx.le (by norm_num)
      linarith
    have : 6 * k * x ≤ 6 * k * y := by nlinarith
    simp only [zero_mul, zero_div]
    linarith
  rcases lt_trichotomy s t with h | h | h
  · have := mono s t hs h; linarith
  · exact h
  · have := mono t s ht h; linarith

theorem continuousOn_h1' (w2 k v a : ℝ) : ContinuousOn (h1' w2 k v a) (Set.Ioi 0) := by
  have c1 : ContinuousOn (fun y : ℝ => -(8 * y ^ 2)⁻¹) (Set.Ioi 0) :=
    ((continuous_const.mul (continuous_pow 2)).continuousOn.inv₀
      fun y hy => mul_ne_zero (by norm_num : (8:ℝ) ≠ 0)
        (pow_ne_zero 2 (ne_of_gt (Set.mem_Ioi.1 hy)))).neg
  have c3 : Continuous (fun y : ℝ => 6 * k * y) := continuous_const.mul continuous_id
  have c4 : Continuous (fun y : ℝ => v * a / 2 * exp (-a * y / 2)) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))
  exact ((c1.add continuousOn_const).add c3.continuousOn).add c4.continuousOn

/-- A sign change of a continuous function on `[a,b]` gives a root in `(a,b)`. -/
theorem root_in_Ioo (f : ℝ → ℝ) (a b : ℝ) (hab : a < b) (hc : ContinuousOn f (Set.Icc a b))
    (h : (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0)) : ∃ r ∈ Set.Ioo a b, f r = 0 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hab.le hc ⟨h1.le, h2.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hfr⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  · obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' hab.le hc ⟨h2.le, h1.le⟩
    refine ⟨r, ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hfr⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

/-- The torsional single-mode example `ω² = -2/5`, `k = 1/100`, `v = 1`, `α² = 4`. -/
def torGrad (y : ℝ) : ℝ := h1' (-2 / 5) (1 / 100) 1 4 y

theorem exp_four_gt : (18:ℝ) < exp 4 := by
  have h := exp_one_gt_d9
  have : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [this]
  have : (2.7:ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  nlinarith

theorem torGrad_quarter : torGrad (1 / 4) < 0 := by
  unfold torGrad h1'
  have he : exp (-4 * (1 / 4) / 2) = exp (-(1 / 2)) := by norm_num
  have h1 : exp (-(1 / 2)) ≤ 1 := by rw [exp_le_one_iff]; norm_num
  rw [he]
  generalize exp (-(1 / 2)) = E at *
  norm_num; linarith

theorem torGrad_half : 0 < torGrad (1 / 2) := by
  unfold torGrad h1'
  have he : exp (-4 * (1 / 2) / 2) = (exp 1)⁻¹ := by rw [← exp_neg]; norm_num
  rw [he]
  have h := exp_one_lt_d9
  have : (1 / 2.7182818286 : ℝ) < (exp 1)⁻¹ := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (exp_pos 1) h
  norm_num at this ⊢; linarith

theorem torGrad_two : torGrad 2 < 0 := by
  unfold torGrad h1'
  have he : exp (-4 * 2 / 2) = (exp 4)⁻¹ := by rw [← exp_neg]; norm_num
  rw [he]
  have : (exp 4)⁻¹ < 1 / 18 := by
    rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) exp_four_gt
  norm_num at this ⊢; linarith

theorem torGrad_five : 0 < torGrad 5 := by
  unfold torGrad h1'
  have := exp_pos (-4 * 5 / 2)
  norm_num at this ⊢; linarith

/-- Three distinct positive roots of the one-mode gap equation with strong torsion. -/
theorem torsion_three_roots :
    ∃ r₁ r₂ r₃ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      torGrad r₁ = 0 ∧ torGrad r₂ = 0 ∧ torGrad r₃ = 0 := by
  have hc : ∀ a b : ℝ, 0 < a → ContinuousOn torGrad (Set.Icc a b) := fun a b ha =>
    (continuousOn_h1' _ _ _ _).mono fun x hx => lt_of_lt_of_le ha hx.1
  obtain ⟨r₁, h₁, e₁⟩ := root_in_Ioo torGrad (1 / 4) (1 / 2) (by norm_num) (hc _ _ (by norm_num))
    (Or.inl ⟨torGrad_quarter, torGrad_half⟩)
  obtain ⟨r₂, h₂, e₂⟩ := root_in_Ioo torGrad (1 / 2) 2 (by norm_num) (hc _ _ (by norm_num))
    (Or.inr ⟨torGrad_half, torGrad_two⟩)
  obtain ⟨r₃, h₃, e₃⟩ := root_in_Ioo torGrad 2 5 (by norm_num) (hc _ _ (by norm_num))
    (Or.inl ⟨torGrad_two, torGrad_five⟩)
  exact ⟨r₁, r₂, r₃, by linarith [h₁.1], by linarith [h₁.2, h₂.1], by linarith [h₂.2, h₃.1],
    e₁, e₂, e₃⟩

/-- The two-mode example `ω₁² = ω₂² = -1/2`, `k = 1/96`, `g₁₂ = 5/32 > 6k`, no torsion. -/
def twoMode : Model 2 where
  w2 := fun _ => -1 / 2
  k := fun _ => 1 / 96
  g := fun _ _ => 5 / 32
  v := fun _ => 0
  a2 := fun _ => 0

theorem twoMode_grad (s : Fin 2 → ℝ) :
    grad twoMode s 0 = -(8 * s 0 ^ 2)⁻¹ - 1 / 4 + s 0 / 16 + 5 / 32 * s 1 ∧
    grad twoMode s 1 = -(8 * s 1 ^ 2)⁻¹ - 1 / 4 + s 1 / 16 + 5 / 32 * s 0 := by
  simp only [grad, h1', G, twoMode, Fin.sum_univ_two]
  norm_num
  constructor <;> ring

theorem twoMode_root_asym : ∀ j, grad twoMode ![1, 2] j = 0 := by
  intro j; fin_cases j <;> simp [twoMode_grad] <;> norm_num

theorem twoMode_root_asym' : ∀ j, grad twoMode ![2, 1] j = 0 := by
  intro j; fin_cases j <;> simp [twoMode_grad] <;> norm_num

theorem twoMode_sym_poly : ∃ r ∈ Set.Ioo (7 / 5 : ℝ) 2, 7 * r ^ 3 - 8 * r ^ 2 - 4 = 0 :=
  root_in_Ioo (fun r : ℝ => 7 * r ^ 3 - 8 * r ^ 2 - 4) (7 / 5) 2 (by norm_num)
    (by fun_prop) (Or.inl ⟨by norm_num, by norm_num⟩)

theorem twoMode_root_sym (r : ℝ) (hr : 0 < r) (hp : 7 * r ^ 3 - 8 * r ^ 2 - 4 = 0) :
    ∀ j, grad twoMode ![r, r] j = 0 := by
  have key : -(8 * r ^ 2)⁻¹ - 1 / 4 + r / 16 + 5 / 32 * r = 0 := by
    field_simp; linarith
  intro j; fin_cases j <;> simpa [twoMode_grad] using key

/-- Three distinct positive stationary points although all `k_j > 0` and `g₁₂ > 0`; the
symmetric one has negative curvature `(4r³)⁻¹ + 6k - g₁₂ < 0` along `(1,-1)`. -/
theorem two_mode_three_roots :
    ∃ r : ℝ, 7 / 5 < r ∧ r < 2 ∧
      (∀ j, grad twoMode ![1, 2] j = 0) ∧ (∀ j, grad twoMode ![2, 1] j = 0) ∧
      (∀ j, grad twoMode ![r, r] j = 0) ∧
      (![(1:ℝ), 2] ≠ ![2, 1]) ∧ (![r, r] ≠ ![(1:ℝ), 2]) ∧ (![r, r] ≠ ![(2:ℝ), 1]) ∧
      (4 * r ^ 3)⁻¹ + 6 * (1 / 96) - 5 / 32 < 0 := by
  obtain ⟨r, hr, hp⟩ := twoMode_sym_poly
  refine ⟨r, hr.1, hr.2, twoMode_root_asym, twoMode_root_asym',
    twoMode_root_sym r (by linarith [hr.1]) hp, ?_, ?_, ?_, ?_⟩
  · intro h; have := congrFun h 0; norm_num at this
  · intro h; have := congrFun h 1; simp at this; linarith [hr.2]
  · intro h; have := congrFun h 1; simp at this; linarith [hr.1]
  · have h3 : (7 / 5 : ℝ) ^ 3 < r ^ 3 := pow_lt_pow_left₀ hr.1 (by norm_num) (by norm_num)
    have : (4 * r ^ 3)⁻¹ < 3 / 32 := by
      rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

/-- Any asymmetric stationary point of a symmetric two-mode model without torsion forces
`g - 6k = (a+b)/(8a²b²) > 0` and `ω² = -(4ab)⁻¹ - 12k(a+b)`. -/
theorem asymmetric_root_forces (w2 k g a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (e0 : -(8 * a ^ 2)⁻¹ + w2 / 2 + 6 * k * a + g * b = 0)
    (e1 : -(8 * b ^ 2)⁻¹ + w2 / 2 + 6 * k * b + g * a = 0) :
    g - 6 * k = (a + b) / (8 * a ^ 2 * b ^ 2) ∧ w2 = -(4 * a * b)⁻¹ - 12 * k * (a + b) := by
  have ha0 := ha.ne'
  have hb0 := hb.ne'
  have hsub : (a - b) * ((a + b) / (8 * a ^ 2 * b ^ 2) + 6 * k - g) = 0 := by
    have : (8 * b ^ 2)⁻¹ - (8 * a ^ 2)⁻¹ = (a - b) * ((a + b) / (8 * a ^ 2 * b ^ 2)) := by
      field_simp; ring
    linear_combination e0 - e1 - this
  have hk : g - 6 * k = (a + b) / (8 * a ^ 2 * b ^ 2) := by
    rcases mul_eq_zero.1 hsub with h | h
    · exact absurd (sub_eq_zero.1 h) hab
    · linarith
  refine ⟨hk, ?_⟩
  have hg : g = 6 * k + (a + b) / (8 * a ^ 2 * b ^ 2) := by linarith
  rw [hg] at e0
  have : w2 / 2 = (8 * a ^ 2)⁻¹ - 6 * k * a - (6 * k + (a + b) / (8 * a ^ 2 * b ^ 2)) * b := by
    linarith
  have h2 : (8 * a ^ 2)⁻¹ - (a + b) / (8 * a ^ 2 * b ^ 2) * b = -(8 * a * b)⁻¹ := by
    field_simp; ring
  have : w2 = 2 * ((8 * a ^ 2)⁻¹ - (a + b) / (8 * a ^ 2 * b ^ 2) * b) - 12 * k * (a + b) := by
    linarith
  rw [this, h2]; field_simp; ring

theorem asymmetric_root_needs_double_well (w2 k g a b : ℝ) (hk : 0 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b)
    (e0 : -(8 * a ^ 2)⁻¹ + w2 / 2 + 6 * k * a + g * b = 0)
    (e1 : -(8 * b ^ 2)⁻¹ + w2 / 2 + 6 * k * b + g * a = 0) : w2 < 0 ∧ 6 * k < g := by
  obtain ⟨h1, h2⟩ := asymmetric_root_forces w2 k g a b ha hb hab e0 e1
  constructor
  · rw [h2]; have : 0 < (4 * a * b)⁻¹ := by positivity
    nlinarith
  · have : 0 < (a + b) / (8 * a ^ 2 * b ^ 2) := by positivity
    linarith

/-! ## Zero tadpole and two-quantum Hermite decoupling -/

/-- `E_Φ[V]`: the potential part of the trial energy (Isserlis and Debye–Waller moments). -/
def potMean (M : Model d) (s : Fin d → ℝ) : ℝ :=
  ∑ j, (M.w2 j / 2 * s j + 3 * M.k j * s j ^ 2 + M.v j * (1 - exp (-M.a2 j * s j / 2))) +
    1 / 2 * ∑ i, ∑ j, G M i j * s i * s j

theorem energy_eq_kinetic_add (M : Model d) (s : Fin d → ℝ) :
    energy M s = ∑ j, (8 * s j)⁻¹ + potMean M s := by
  unfold energy potMean h1
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring

/-- `E_Φ[V_res]` for `V_res = V - ½∑Ω_j² q_j² - (E - ½∑Ω_j)`, with `E_Φ[q_j²] = s_j`. -/
def residualMean (M : Model d) (s : Fin d → ℝ) : ℝ :=
  potMean M s - ∑ j, ((2 * s j)⁻¹) ^ 2 / 2 * s j - (energy M s - ∑ j, (2 * s j)⁻¹ / 2)

/-- The residual interaction has zero Gaussian mean at every positive variance vector. -/
theorem potMean_residual_zero (M : Model d) (s : Fin d → ℝ) (hs : ∀ j, 0 < s j) :
    residualMean M s = 0 := by
  unfold residualMean
  rw [energy_eq_kinetic_add]
  have e1 : ∀ j, ((2 * s j)⁻¹) ^ 2 / 2 * s j = (8 * s j)⁻¹ := by
    intro j; have := (hs j).ne'; field_simp; ring
  have e2 : ∀ j, (2 * s j)⁻¹ / 2 = (8 * s j)⁻¹ + (8 * s j)⁻¹ := by
    intro j; have := (hs j).ne'; field_simp; ring
  simp only [e1, e2, Finset.sum_add_distrib]
  ring

/-- `E_Φ[(q_j²/s_j - 1) V]`, evaluated monomial by monomial:
`E[(q²/s-1)q²] = 2s`, `E[(q²/s-1)q⁴] = 12s²`, `E[(q_j²/s_j-1)q_i²q_j²] = 2s_is_j`,
`E[(q²/s-1)(1-cos αq)] = α²s e^{-α²s/2}`; monomials not involving `q_j` and the odd cubic
Fermi monomials contribute `0`. -/
def hermiteMoment (M : Model d) (s : Fin d → ℝ) (j : Fin d) : ℝ :=
  M.w2 j / 2 * (2 * s j) + M.k j * (12 * s j ^ 2) + (∑ i, G M i j * s i) * (2 * s j) +
    M.v j * (M.a2 j * s j * exp (-M.a2 j * s j / 2))

/-- `E_Φ[(2Ω_j q_j² - 1) V_res]`, using `E[(q²/s-1)·½Ω²q²] = Ω² s` and `Ω_j = (2s_j)⁻¹`. -/
def hermiteResidual (M : Model d) (s : Fin d → ℝ) (j : Fin d) : ℝ :=
  hermiteMoment M s j - ((2 * s j)⁻¹) ^ 2 * s j

theorem hermiteResidual_eq (M : Model d) (s : Fin d → ℝ) (j : Fin d) (hs : 0 < s j) :
    hermiteResidual M s j = 2 * s j * grad M s j := by
  unfold hermiteResidual hermiteMoment grad h1'
  have := hs.ne'
  field_simp; ring

/-- Two-quantum Brillouin decoupling holds in mode `j` iff the energy is stationary in `s_j`. -/
theorem hermite_decoupling_iff (M : Model d) (s : Fin d → ℝ) (j : Fin d) (hs : 0 < s j) :
    hermiteResidual M s j = 0 ↔ grad M s j = 0 := by
  rw [hermiteResidual_eq M s j hs]
  constructor
  · intro h; rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact h
  · intro h; rw [h, mul_zero]

/-- At every stationary point all `d` Hermite-weighted residual moments vanish. -/
theorem brillouin_at_stationary (M : Model d) (s : Fin d → ℝ) (hs : ∀ j, 0 < s j)
    (hg : ∀ j, grad M s j = 0) : residualMean M s = 0 ∧ ∀ j, hermiteResidual M s j = 0 :=
  ⟨potMean_residual_zero M s hs, fun j => (hermite_decoupling_iff M s j (hs j)).2 (hg j)⟩

end

end KmsRombergSchaGevp.Scha
