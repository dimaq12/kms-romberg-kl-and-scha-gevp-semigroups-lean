import Mathlib

/-!
# Per-level bound of the imaginary-time GEVP and the deperturbed Fermi dyad

* `corr`, `corr_sum_left`, `corr_comm`: the correlation form `vᵀ V ᵀ e^{-βH} V w`.
* `gevp_level_bound`, `gevp_energy_bound`: for every level `k`, the `k`-th generalised
  eigenvalue satisfies `Λ_k ≤ e^{-(β₂-β₁)E_k}`, i.e. `-ln Λ_k/(β₂-β₁) ≥ E_k`.
* `gap_example_under`, `gap_example_over`: with `H = diag(0,1,4)` the gap estimator
  `Ê₁ - Ê₀` can fall strictly below or rise strictly above `E₁ - E₀ = 1`.
* `rspt2_diverges`: `ε₁ + W²/Δ → ±∞` as `Δ → 0±`.
* `fermi_charpoly`, `fermi_trace`, `fermi_gap_ge`, `fermi_gap_at_zero`, `fermi_taylor`:
  the `2×2` secular block has smooth eigenvalues, conserves the trace, keeps the gap at least
  `2|W|`, and agrees with second-order perturbation theory up to `W⁴/Δ³`.
-/

open Finset Real Filter Topology

namespace KmsRombergSchaGevp.Gevp

noncomputable section

variable {N r : ℕ}

/-- `C(β)(x,y) = ∑_i e^{-βE_i} (Vx)_i (Vy)_i`. -/
def corr (E : Fin N → ℝ) (V : (Fin r → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (β : ℝ) (x y : Fin r → ℝ) : ℝ :=
  ∑ i, exp (-β * E i) * V x i * V y i

theorem corr_comm (E : Fin N → ℝ) (V : (Fin r → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (β : ℝ)
    (x y : Fin r → ℝ) : corr E V β x y = corr E V β y x := by
  unfold corr; exact Finset.sum_congr rfl fun i _ => by ring

theorem corr_sum_left (E : Fin N → ℝ) (V : (Fin r → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (β : ℝ) {m : ℕ}
    (a : Fin m → ℝ) (u : Fin m → Fin r → ℝ) (y : Fin r → ℝ) :
    corr E V β (∑ b, a b • u b) y = ∑ b, a b * corr E V β (u b) y := by
  unfold corr
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

/-- Per-level variational bound. Let `u₀,…,u_k` be `C(β₁)`-orthonormal generalised
eigenvectors, `C(β₂)u_b = Λ_b C(β₁)u_b`, with `Λ₀ ≥ … ≥ Λ_k`, and let the levels `E` be sorted.
Then `Λ_k ≤ e^{-(β₂-β₁)E_k}`. -/
theorem gevp_level_bound (E : Fin N → ℝ) (hE : Monotone E) (V : (Fin r → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (β₁ β₂ : ℝ) (hβ : β₁ < β₂) (k : ℕ) (hk : k < N) (u : Fin (k + 1) → Fin r → ℝ)
    (Λ : Fin (k + 1) → ℝ) (hΛ : Antitone Λ)
    (h1 : ∀ a b, corr E V β₁ (u a) (u b) = if a = b then 1 else 0)
    (h2 : ∀ a b, corr E V β₂ (u a) (u b) = if a = b then Λ a else 0) :
    Λ (Fin.last k) ≤ exp (-(β₂ - β₁) * E ⟨k, hk⟩) := by
  -- a nonzero combination whose image vanishes on the first `k` levels
  set A : Matrix (Fin k) (Fin (k + 1)) ℝ := fun j b => V (u b) ⟨j, by omega⟩
  have hker : LinearMap.ker (Matrix.mulVecLin A) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨a, ha, hne⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at ha
  set x : Fin r → ℝ := ∑ b, a b • u b
  have hVx : ∀ i : Fin N, (i : ℕ) < k → V x i = 0 := by
    intro i hi
    have := congrFun ha ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, A, Pi.zero_apply] at this
    simp only [x, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_comm]
  -- the two Rayleigh quotients
  have hc1 : corr E V β₁ x x = ∑ b, a b ^ 2 := by
    rw [corr_sum_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [corr_comm, corr_sum_left]
    simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hc2 : corr E V β₂ x x = ∑ b, Λ b * a b ^ 2 := by
    rw [corr_sum_left]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [corr_comm, corr_sum_left]
    simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hpos : 0 < ∑ b, a b ^ 2 := by
    obtain ⟨b0, hb0⟩ : ∃ b, a b ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hle : a b0 ^ 2 ≤ ∑ b, a b ^ 2 :=
      Finset.single_le_sum (f := fun b => a b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ b0)
    have : 0 < a b0 ^ 2 := by positivity
    linarith
  have hlow : Λ (Fin.last k) * ∑ b, a b ^ 2 ≤ corr E V β₂ x x := by
    rw [hc2, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_right (hΛ (Fin.le_last b)) (sq_nonneg _)
  have hup : corr E V β₂ x x ≤ exp (-(β₂ - β₁) * E ⟨k, hk⟩) * corr E V β₁ x x := by
    unfold corr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : (i : ℕ) < k
    · rw [hVx i hi]; simp
    · have hEi : E ⟨k, hk⟩ ≤ E i := hE (by rw [Fin.mk_le_mk]; omega)
      have hsplit : exp (-β₂ * E i) = exp (-(β₂ - β₁) * E i) * exp (-β₁ * E i) := by
        rw [← exp_add]; ring_nf
      have hmono : exp (-(β₂ - β₁) * E i) ≤ exp (-(β₂ - β₁) * E ⟨k, hk⟩) := by
        rw [exp_le_exp]; nlinarith
      rw [hsplit]
      have : 0 ≤ exp (-β₁ * E i) * V x i * V x i := by
        have := exp_pos (-β₁ * E i); nlinarith [mul_self_nonneg (V x i)]
      nlinarith
  rw [hc1] at hup
  have := le_trans hlow hup
  exact le_of_mul_le_mul_right this hpos

/-- `Ê_k = -ln Λ_k/(β₂-β₁) ≥ E_k`. -/
theorem gevp_energy_bound (E : Fin N → ℝ) (hE : Monotone E) (V : (Fin r → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (β₁ β₂ : ℝ) (hβ : β₁ < β₂) (k : ℕ) (hk : k < N) (u : Fin (k + 1) → Fin r → ℝ)
    (Λ : Fin (k + 1) → ℝ) (hΛ : Antitone Λ) (hpos : 0 < Λ (Fin.last k))
    (h1 : ∀ a b, corr E V β₁ (u a) (u b) = if a = b then 1 else 0)
    (h2 : ∀ a b, corr E V β₂ (u a) (u b) = if a = b then Λ a else 0) :
    E ⟨k, hk⟩ ≤ -Real.log (Λ (Fin.last k)) / (β₂ - β₁) := by
  have h := gevp_level_bound E hE V β₁ β₂ hβ k hk u Λ hΛ h1 h2
  have hl := Real.log_le_log hpos h
  rw [Real.log_exp] at hl
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! ## Gap estimators are not variational -/

/-- `H = diag(0,1,4)`. -/
def E3 : Fin 3 → ℝ := ![0, 1, 4]

/-- Trial basis contaminating the ground state: columns `e₀ + e₂`, `e₁`. -/
def VA : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.mulVecLin !![1, 0; 0, 1; 1, 0]

/-- Trial basis contaminating the first excited state: columns `e₀`, `e₁ + e₂`. -/
def VB : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.mulVecLin !![1, 0; 0, 1; 0, 1]

theorem corrA (β : ℝ) (x y : Fin 2 → ℝ) :
    corr E3 VA β x y = (1 + exp (-β * 4)) * x 0 * y 0 + exp (-β) * x 1 * y 1 := by
  simp [corr, VA, E3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

theorem corrB (β : ℝ) (x y : Fin 2 → ℝ) :
    corr E3 VB β x y = x 0 * y 0 + (exp (-β) + exp (-β * 4)) * x 1 * y 1 := by
  simp [corr, VB, E3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

theorem exp_neg_one_lt_half : exp (-1) < 1 / 2 := by
  have := exp_one_gt_d9
  rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]; linarith

/-- Trial basis `A`: the generalised eigenvalues for `β₁ = 0`, `β₂ = 1` are
`Λ₀ = (1 + e^{-4})/2 ≥ Λ₁ = e^{-1}` (the form is diagonal); `Ê₀ > E₀ = 0`, `Ê₁ = E₁ = 1`, and
the gap estimator is strictly below `E₁ - E₀ = 1`. -/
theorem gap_example_under :
    (∀ x y : Fin 2 → ℝ, corr E3 VA 0 x y = 2 * x 0 * y 0 + x 1 * y 1) ∧
    (∀ x y : Fin 2 → ℝ, corr E3 VA 1 x y = (1 + exp (-4)) * x 0 * y 0 + exp (-1) * x 1 * y 1) ∧
    exp (-1) ≤ (1 + exp (-4)) / 2 ∧
    0 < -Real.log ((1 + exp (-4)) / 2) ∧ -Real.log (exp (-1)) = 1 ∧
    -Real.log (exp (-1)) - -Real.log ((1 + exp (-4)) / 2) < 1 := by
  have h4 : exp (-4) < 1 := by simp
  have h4p := exp_pos (-4)
  have hlt : (1 + exp (-4)) / 2 < 1 := by linarith
  have hlogneg : Real.log ((1 + exp (-4)) / 2) < 0 := Real.log_neg (by positivity) hlt
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, ?_, ?_, ?_⟩
  · rw [corrA]; norm_num
  · rw [corrA]; norm_num
  · linarith [exp_neg_one_lt_half]
  · linarith
  · rw [Real.log_exp]; norm_num
  · rw [Real.log_exp]; linarith

/-- Trial basis `B`: `Λ₀ = 1 ≥ Λ₁ = (e^{-1} + e^{-4})/2`; `Ê₀ = E₀ = 0`, `Ê₁ > E₁ = 1`, and
the gap estimator is strictly above `E₁ - E₀ = 1`. -/
theorem gap_example_over :
    (∀ x y : Fin 2 → ℝ, corr E3 VB 0 x y = x 0 * y 0 + 2 * x 1 * y 1) ∧
    (∀ x y : Fin 2 → ℝ, corr E3 VB 1 x y = x 0 * y 0 + (exp (-1) + exp (-4)) * x 1 * y 1) ∧
    (exp (-1) + exp (-4)) / 2 ≤ 1 ∧
    -Real.log 1 = 0 ∧ 1 < -Real.log ((exp (-1) + exp (-4)) / 2) ∧
    1 < -Real.log ((exp (-1) + exp (-4)) / 2) - -Real.log 1 := by
  have h41 : exp (-4) < exp (-1) := by rw [exp_lt_exp]; norm_num
  have h4p := exp_pos (-4)
  have hlt : (exp (-1) + exp (-4)) / 2 < exp (-1) := by linarith
  have hlog : Real.log ((exp (-1) + exp (-4)) / 2) < -1 := by
    have := Real.log_lt_log (by positivity) hlt
    rwa [Real.log_exp] at this
  refine ⟨fun x y => ?_, fun x y => ?_, ?_, by simp, by linarith, ?_⟩
  · rw [corrB]; norm_num
  · rw [corrB]; norm_num
  · linarith [exp_neg_one_lt_half]
  · simp; linarith

/-! ## The deperturbed Fermi dyad -/

/-- Second-order Rayleigh–Schrödinger level `ε₁ + W²/Δ` diverges as `Δ → 0±`. -/
theorem rspt2_diverges (ε₁ W : ℝ) (hW : W ≠ 0) :
    Tendsto (fun Δ : ℝ => ε₁ + W ^ 2 / Δ) (𝓝[>] 0) atTop ∧
      Tendsto (fun Δ : ℝ => ε₁ + W ^ 2 / Δ) (𝓝[<] 0) atBot := by
  have hW2 : 0 < W ^ 2 := by positivity
  constructor
  · have := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hW2
    simp only [div_eq_mul_inv]
    exact tendsto_atTop_add_const_left _ ε₁ this
  · have := (tendsto_inv_nhdsLT_zero (𝕜 := ℝ)).const_mul_atBot hW2
    simp only [div_eq_mul_inv]
    exact tendsto_atBot_add_const_left _ ε₁ this

/-- `√(Δ²/4 + W²)`. -/
def halfGap (ε₁ ε₂ W : ℝ) : ℝ := Real.sqrt ((ε₁ - ε₂) ^ 2 / 4 + W ^ 2)

/-- `ε± = (ε₁+ε₂)/2 ± √(Δ²/4 + W²)`. -/
def epsPlus (ε₁ ε₂ W : ℝ) : ℝ := (ε₁ + ε₂) / 2 + halfGap ε₁ ε₂ W

def epsMinus (ε₁ ε₂ W : ℝ) : ℝ := (ε₁ + ε₂) / 2 - halfGap ε₁ ε₂ W

theorem halfGap_sq (ε₁ ε₂ W : ℝ) : halfGap ε₁ ε₂ W ^ 2 = (ε₁ - ε₂) ^ 2 / 4 + W ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Both `ε±` are eigenvalues of `[[ε₁, W], [W, ε₂]]`. -/
theorem fermi_charpoly (ε₁ ε₂ W : ℝ) :
    (!![ε₁, W; W, ε₂] - epsPlus ε₁ ε₂ W • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      (!![ε₁, W; W, ε₂] - epsMinus ε₁ ε₂ W • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  have h := halfGap_sq ε₁ ε₂ W
  constructor <;>
  · rw [Matrix.det_fin_two]
    simp [epsPlus, epsMinus]
    linear_combination h

theorem fermi_trace (ε₁ ε₂ W : ℝ) : epsPlus ε₁ ε₂ W + epsMinus ε₁ ε₂ W = ε₁ + ε₂ := by
  unfold epsPlus epsMinus; ring

/-- The avoided crossing keeps the gap at least `2|W|`. -/
theorem fermi_gap_ge (ε₁ ε₂ W : ℝ) : 2 * |W| ≤ epsPlus ε₁ ε₂ W - epsMinus ε₁ ε₂ W := by
  unfold epsPlus epsMinus halfGap
  have : |W| = Real.sqrt (W ^ 2) := (Real.sqrt_sq_eq_abs W).symm
  rw [this]
  have := Real.sqrt_le_sqrt (show W ^ 2 ≤ (ε₁ - ε₂) ^ 2 / 4 + W ^ 2 by nlinarith [sq_nonneg (ε₁ - ε₂)])
  linarith

theorem fermi_gap_at_zero (ε W : ℝ) : epsPlus ε ε W - epsMinus ε ε W = 2 * |W| := by
  unfold epsPlus epsMinus halfGap
  simp [Real.sqrt_sq_eq_abs]
  ring

/-- Away from degeneracy (`Δ = ε₁ - ε₂ > 0`) the upper eigenvalue agrees with second-order
perturbation theory to `W⁴/Δ³`: `ε₁ + W²/Δ - W⁴/Δ³ ≤ ε₊ ≤ ε₁ + W²/Δ`. -/
theorem fermi_taylor (ε₁ ε₂ W : ℝ) (hΔ : 0 < ε₁ - ε₂) :
    ε₁ + W ^ 2 / (ε₁ - ε₂) - W ^ 4 / (ε₁ - ε₂) ^ 3 ≤ epsPlus ε₁ ε₂ W ∧
      epsPlus ε₁ ε₂ W ≤ ε₁ + W ^ 2 / (ε₁ - ε₂) := by
  set Δ := ε₁ - ε₂
  have he : (ε₁ + ε₂) / 2 = ε₁ - Δ / 2 := by simp only [Δ]; ring
  unfold epsPlus
  rw [he]
  set p := W ^ 2
  have hp : 0 ≤ p := sq_nonneg W
  have hW4 : W ^ 4 = p ^ 2 := by simp only [p]; ring
  rw [hW4]
  have hD : halfGap ε₁ ε₂ W = Real.sqrt (Δ ^ 2 / 4 + p) := rfl
  rw [hD]
  constructor
  · set B := Δ / 2 + p / Δ - p ^ 2 / Δ ^ 3
    suffices h : B ≤ Real.sqrt (Δ ^ 2 / 4 + p) by simp only [B] at h; linarith
    by_cases hB : B ≤ 0
    · exact le_trans hB (Real.sqrt_nonneg _)
    · push Not at hB
      rw [Real.le_sqrt hB.le (by positivity)]
      have hB' : 0 < Δ ^ 4 / 2 + p * Δ ^ 2 - p ^ 2 := by
        have : B = (Δ ^ 4 / 2 + p * Δ ^ 2 - p ^ 2) / Δ ^ 3 := by
          simp only [B]; field_simp
        rw [this] at hB
        exact (div_pos_iff_of_pos_right (by positivity)).1 hB
      have hp2 : p ≤ 2 * Δ ^ 2 := by
        by_contra h; push Not at h
        nlinarith [sq_nonneg Δ, mul_pos hΔ hΔ]
      have hBsq : B ^ 2 = (Δ ^ 8 / 4 + p * Δ ^ 6 + p ^ 4 - 2 * p ^ 3 * Δ ^ 2) / Δ ^ 6 := by
        simp only [B]; field_simp; ring
      rw [hBsq, div_le_iff₀ (by positivity)]
      have : p ^ 4 ≤ 2 * p ^ 3 * Δ ^ 2 := by
        have := pow_nonneg hp 3
        nlinarith
      nlinarith
  · suffices h : Real.sqrt (Δ ^ 2 / 4 + p) ≤ Δ / 2 + p / Δ by linarith
    rw [Real.sqrt_le_left (by positivity)]
    have : (Δ / 2 + p / Δ) ^ 2 = Δ ^ 2 / 4 + p + p ^ 2 / Δ ^ 2 := by field_simp; ring
    rw [this]
    have : 0 ≤ p ^ 2 / Δ ^ 2 := by positivity
    linarith

end

end KmsRombergSchaGevp.Gevp
