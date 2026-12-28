import Mathlib

/-!
# Three-level Romberg extrapolation, coupled variance, Debye–Waller and tail closures

* `romberg_bias`, `romberg_sixth`: `(64Y₃ - 20Y₂ + Y₁)/45` on the grids `τ, 2τ, 4τ` cancels the
  `τ²` and `τ⁴` terms exactly; a pure `a₆τ⁶` remainder leaves `64 a₆ τ⁶`.
* `romberg_var_indep`, `romberg_var_indep_ge`: independent levels inflate the variance by
  `(4096σ₃² + 400σ₂² + σ₁²)/2025 ≥ 4497/2025 σ² > 2.22 σ²`.
* `sqrt_variance_add_le`, `romberg_coupled`: on shared coordinates the standard deviation of
  the extrapolant is at most `sd(Y₃) + (20/45)δ₂ + (1/45)δ₁`.
* `debye_waller`: `E[1 - cos(α(u+ξ))] = 1 - e^{-α²σ²/2} cos(αu)` for `ξ ~ N(0,σ²)`.
* `jensen_exp`: the first-order dressed weight `e^{-E[S]}` never exceeds `E[e^{-S}]`.
* `cumulant_overshoot`, `cumulant_undershoot`: the second-order closure `e^{-E S + Var S/2}`
  can lie strictly above or strictly below `E[e^{-S}]`.
-/

open MeasureTheory ProbabilityTheory Real

namespace KmsRombergSchaGevp.Romberg

noncomputable section

/-! ## Bias cancellation -/

/-- `R(Y₁,Y₂,Y₃) = (64Y₃ - 20Y₂ + Y₁)/45` with `Y₁` on the coarsest grid. -/
def romberg (y1 y2 y3 : ℝ) : ℝ := (64 * y3 - 20 * y2 + y1) / 45

theorem romberg_weights : ((64:ℝ) - 20 + 1) / 45 = 1 := by norm_num

theorem romberg_const (c : ℝ) : romberg c c c = c := by unfold romberg; ring

/-- For `f(t) = E* + a₂t² + a₄t⁴ + R(t)` the extrapolant on `4τ, 2τ, τ` keeps only `R`. -/
theorem romberg_bias (Es a2 a4 τ : ℝ) (R : ℝ → ℝ) :
    romberg (Es + a2 * (4 * τ) ^ 2 + a4 * (4 * τ) ^ 4 + R (4 * τ))
      (Es + a2 * (2 * τ) ^ 2 + a4 * (2 * τ) ^ 4 + R (2 * τ))
      (Es + a2 * τ ^ 2 + a4 * τ ^ 4 + R τ) - Es =
      (64 * R τ - 20 * R (2 * τ) + R (4 * τ)) / 45 := by
  unfold romberg; ring

/-- A pure sixth-order remainder survives as `64 a₆ τ⁶ = a₆ (4τ)⁶ / 64`. -/
theorem romberg_sixth (a6 τ : ℝ) :
    (64 * (a6 * τ ^ 6) - 20 * (a6 * (2 * τ) ^ 6) + a6 * (4 * τ) ^ 6) / 45 = 64 * a6 * τ ^ 6 ∧
      64 * a6 * τ ^ 6 = a6 * (4 * τ) ^ 6 / 64 := by
  constructor <;> ring

/-- Decomposition used for the coupled estimate. -/
theorem romberg_split (y1 y2 y3 : ℝ) :
    romberg y1 y2 y3 = y3 + (-(20:ℝ) / 45) * (y2 - y3) + (1 / 45) * (y1 - y3) := by
  unfold romberg; ring

/-! ## Variance of independent levels -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Weights of the three levels. -/
def wts : Fin 3 → ℝ := ![1 / 45, -20 / 45, 64 / 45]

omit [MeasurableSpace Ω] in
theorem romberg_eq_sum (Y : Fin 3 → Ω → ℝ) :
    (fun ω => romberg (Y 0 ω) (Y 1 ω) (Y 2 ω)) = ∑ i, fun ω => wts i * Y i ω := by
  funext ω
  simp only [Finset.sum_apply, Fin.sum_univ_three, wts, romberg]
  simp
  ring

omit [IsProbabilityMeasure μ] in
/-- Independent levels: `Var R = (4096 Var Y₃ + 400 Var Y₂ + Var Y₁)/2025`. -/
theorem romberg_var_indep (Y : Fin 3 → Ω → ℝ) (hm : ∀ i, MemLp (Y i) 2 μ)
    (hind : ∀ i j, i ≠ j → Y i ⟂ᵢ[μ] Y j) :
    variance (fun ω => romberg (Y 0 ω) (Y 1 ω) (Y 2 ω)) μ =
      (4096 * variance (Y 2) μ + 400 * variance (Y 1) μ + variance (Y 0) μ) / 2025 := by
  rw [romberg_eq_sum]
  rw [IndepFun.variance_sum (fun i _ => (hm i).const_mul (wts i))]
  · simp only [variance_const_mul, Fin.sum_univ_three, wts]
    simp
    ring
  · intro i _ j _ hij
    exact (hind i j hij).comp (measurable_const_mul (wts i)) (measurable_const_mul (wts j))

omit [IsProbabilityMeasure μ] in
theorem romberg_var_indep_ge (Y : Fin 3 → Ω → ℝ) (hm : ∀ i, MemLp (Y i) 2 μ)
    (hind : ∀ i j, i ≠ j → Y i ⟂ᵢ[μ] Y j) (σ2 : ℝ) (hσ : ∀ i, σ2 ≤ variance (Y i) μ) :
    4497 / 2025 * σ2 ≤ variance (fun ω => romberg (Y 0 ω) (Y 1 ω) (Y 2 ω)) μ := by
  rw [romberg_var_indep Y hm hind]
  have := hσ 0; have := hσ 1; have := hσ 2
  linarith

theorem inflation_gt : (222:ℝ) / 100 < 4497 / 2025 := by norm_num

/-! ## Coupled levels -/

theorem covariance_sq_le (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ variance X μ * variance Y μ := by
  have h : ∀ t : ℝ, 0 ≤ variance Y μ * (t * t) + 2 * cov[X, Y; μ] * t + variance X μ := by
    intro t
    have hv := variance_nonneg (fun ω => X ω + t * Y ω) μ
    have hadd := variance_add hX (hY.const_mul t)
    have e1 : (X + fun ω => t * Y ω) = fun ω => X ω + t * Y ω := rfl
    rw [e1, covariance_const_mul_right, variance_const_mul] at hadd
    nlinarith [hadd]
  have := discrim_le_zero h
  unfold discrim at this
  nlinarith

/-- `sd(X + Y) ≤ sd(X) + sd(Y)`. -/
theorem sqrt_variance_add_le (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Real.sqrt (variance (fun ω => X ω + Y ω) μ) ≤
      Real.sqrt (variance X μ) + Real.sqrt (variance Y μ) := by
  have hvX := variance_nonneg X μ
  have hvY := variance_nonneg Y μ
  have hadd := variance_add hX hY
  have e1 : (X + Y) = fun ω => X ω + Y ω := rfl
  rw [e1] at hadd
  have hcs := covariance_sq_le X Y hX hY
  have hc : cov[X, Y; μ] ≤ Real.sqrt (variance X μ) * Real.sqrt (variance Y μ) := by
    rw [← Real.sqrt_mul hvX]
    exact Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_le_left (by positivity)]
  have hx := Real.sq_sqrt hvX
  have hy := Real.sq_sqrt hvY
  rw [hadd]
  nlinarith

omit [IsProbabilityMeasure μ] in
theorem sqrt_variance_const_mul (c : ℝ) (X : Ω → ℝ) :
    Real.sqrt (variance (fun ω => c * X ω) μ) = |c| * Real.sqrt (variance X μ) := by
  rw [variance_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem variance_le_sq_dev (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ) (m : ℝ) :
    variance X μ ≤ ∫ ω, (X ω - m) ^ 2 ∂μ := by
  have h1 : variance X μ = variance (fun ω => X ω - m) μ := (variance_sub_const hX m).symm
  rw [h1]
  have := variance_le_expectation_sq (μ := μ) (X := fun ω => X ω - m) (hX.sub aestronglyMeasurable_const)
  simpa using this

/-- Mode-locked coupling: if `‖Y_ℓ - Y₃ - m_ℓ‖_{L²} ≤ δ_ℓ`, then
`sd(R) ≤ sd(Y₃) + (20/45)δ₂ + (1/45)δ₁`. -/
theorem romberg_coupled (Y1 Y2 Y3 : Ω → ℝ) (h1 : MemLp Y1 2 μ) (h2 : MemLp Y2 2 μ)
    (h3 : MemLp Y3 2 μ) (m1 m2 δ1 δ2 : ℝ)
    (hd2 : Real.sqrt (∫ ω, (Y2 ω - Y3 ω - m2) ^ 2 ∂μ) ≤ δ2)
    (hd1 : Real.sqrt (∫ ω, (Y1 ω - Y3 ω - m1) ^ 2 ∂μ) ≤ δ1) :
    Real.sqrt (variance (fun ω => romberg (Y1 ω) (Y2 ω) (Y3 ω)) μ) ≤
      Real.sqrt (variance Y3 μ) + 20 / 45 * δ2 + 1 / 45 * δ1 := by
  set A : Ω → ℝ := fun ω => (-(20:ℝ) / 45) * (Y2 ω - Y3 ω)
  set B : Ω → ℝ := fun ω => (1 / 45 : ℝ) * (Y1 ω - Y3 ω)
  have hA : MemLp A 2 μ := (h2.sub h3).const_mul _
  have hB : MemLp B 2 μ := (h1.sub h3).const_mul _
  have hsplit : (fun ω => romberg (Y1 ω) (Y2 ω) (Y3 ω)) = fun ω => (Y3 ω + A ω) + B ω := by
    funext ω; simp only [A, B]; rw [romberg_split]
  rw [hsplit]
  have s1 := sqrt_variance_add_le (fun ω => Y3 ω + A ω) B (h3.add hA) hB
  have s2 := sqrt_variance_add_le Y3 A h3 hA
  have sA : Real.sqrt (variance A μ) ≤ 20 / 45 * δ2 := by
    simp only [A]
    rw [sqrt_variance_const_mul]
    have hv := variance_le_sq_dev (fun ω => Y2 ω - Y3 ω)
      (h2.sub h3).aestronglyMeasurable m2
    have : Real.sqrt (variance (fun ω => Y2 ω - Y3 ω) μ) ≤ δ2 :=
      le_trans (Real.sqrt_le_sqrt hv) hd2
    rw [show |(-(20:ℝ) / 45)| = 20 / 45 by norm_num [abs_div]]
    nlinarith
  have sB : Real.sqrt (variance B μ) ≤ 1 / 45 * δ1 := by
    simp only [B]
    rw [sqrt_variance_const_mul]
    have hv := variance_le_sq_dev (fun ω => Y1 ω - Y3 ω)
      (h1.sub h3).aestronglyMeasurable m1
    have : Real.sqrt (variance (fun ω => Y1 ω - Y3 ω) μ) ≤ δ1 :=
      le_trans (Real.sqrt_le_sqrt hv) hd1
    rw [show |(1 / 45 : ℝ)| = 1 / 45 by norm_num]
    nlinarith
  linarith

/-! ## Debye–Waller -/

theorem integrable_cexp_mul_I (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (α * x * Complex.I)) ν := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (α * x * Complex.I)).aestronglyMeasurable
  · filter_upwards with x
    have : (α : ℂ) * x * Complex.I = ((α * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]

theorem integrable_cos_shift (ν : Measure ℝ) [IsProbabilityMeasure ν] (α u : ℝ) :
    Integrable (fun x : ℝ => cos (α * (u + x))) ν := by
  refine (integrable_const (1:ℝ)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ => cos (α * (u + x))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs]; exact abs_cos_le_one _

/-- `E[1 - cos(α(u+ξ))] = 1 - e^{-α²σ²/2} cos(αu)` for `ξ ~ N(0, σ²)`. -/
theorem debye_waller (σ2 : NNReal) (α u : ℝ) :
    ∫ x, (1 - cos (α * (u + x))) ∂(gaussianReal 0 σ2) =
      1 - exp (-(α ^ 2 * σ2 / 2)) * cos (α * u) := by
  set ν := gaussianReal 0 σ2
  have hchar := charFun_gaussianReal (μ := 0) (v := σ2) α
  rw [charFun_apply_real] at hchar
  have hcos : ∀ x : ℝ, cos (α * (u + x)) =
      (Complex.exp (α * u * Complex.I) * Complex.exp (α * x * Complex.I)).re := by
    intro x
    rw [← Complex.exp_add]
    have : (α : ℂ) * u * Complex.I + α * x * Complex.I = ((α * (u + x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  have hint := (integrable_cexp_mul_I ν α).const_mul (Complex.exp (α * u * Complex.I))
  have hre : ∫ x, cos (α * (u + x)) ∂ν = exp (-(α ^ 2 * σ2 / 2)) * cos (α * u) := by
    simp_rw [hcos]
    have h1 := integral_re hint
    simp only [RCLike.re_to_complex] at h1
    rw [h1, integral_const_mul, hchar]
    have : ((α : ℂ) * (0:ℝ) * Complex.I - (σ2 : ℝ) * (α : ℂ) ^ 2 / 2) =
        ((-(α ^ 2 * σ2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_exp, Complex.re_mul_ofReal]
    have : (α : ℂ) * u * Complex.I = ((α * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
    ring
  rw [integral_sub (integrable_const 1) (integrable_cos_shift ν α u), hre]
  simp

/-! ## First-order Jensen dressing versus second-order cumulant dressing -/

/-- `e^{-E[S]} ≤ E[e^{-S}]`. -/
theorem jensen_exp (S : Ω → ℝ) (hS : Integrable S μ) (hE : Integrable (fun ω => exp (-S ω)) μ) :
    exp (-∫ ω, S ω ∂μ) ≤ ∫ ω, exp (-S ω) ∂μ := by
  set m := ∫ ω, S ω ∂μ
  have hpt : ∀ ω, exp (-m) * (1 - (S ω - m)) ≤ exp (-S ω) := by
    intro ω
    have h := add_one_le_exp (-(S ω - m))
    have : exp (-m) * exp (-(S ω - m)) = exp (-S ω) := by rw [← exp_add]; ring_nf
    nlinarith [exp_pos (-m)]
  have hSm : Integrable (fun ω => S ω - m) μ := hS.sub (integrable_const m)
  have h1m : Integrable (fun ω => 1 - (S ω - m)) μ := (integrable_const 1).sub hSm
  have hint : Integrable (fun ω => exp (-m) * (1 - (S ω - m))) μ := h1m.const_mul _
  have hle := integral_mono hint hE hpt
  have hval : ∫ ω, exp (-m) * (1 - (S ω - m)) ∂μ = exp (-m) := by
    rw [integral_const_mul, integral_sub (integrable_const 1) hSm,
      integral_sub hS (integrable_const m)]
    simp [m]
  linarith

/-- Symmetric two-point law `S = ±1`: mean `0`, variance `1`, and the second-order closure
`e^{1/2}` overshoots `E[e^{-S}] = cosh 1`. -/
theorem cumulant_overshoot :
    (1 / 2 : ℝ) * 1 + 1 / 2 * (-1) = 0 ∧ (1 / 2 : ℝ) * 1 ^ 2 + 1 / 2 * (-1) ^ 2 = 1 ∧
      (1 / 2) * exp (-1) + (1 / 2) * exp 1 < exp (-0 + 1 / 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have he1 := exp_one_lt_d9
  have he2 := exp_one_gt_d9
  have hinv : exp (-1) < 0.37 := by
    rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num)]; linarith
  have hhalf : (1.6 : ℝ) < exp (1 / 2) := by
    have hsq : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos (1 / 2)]
  norm_num
  linarith

/-- Skewed two-point law `S = -3` (prob. `1/10`), `S = 1/3` (prob. `9/10`): mean `0`,
variance `1`, and the closure `e^{1/2}` undershoots `E[e^{-S}]`. -/
theorem cumulant_undershoot :
    (1 / 10 : ℝ) * (-3) + 9 / 10 * (1 / 3) = 0 ∧ (1 / 10 : ℝ) * (-3) ^ 2 + 9 / 10 * (1 / 3) ^ 2 = 1 ∧
      exp (-0 + 1 / 2) < (1 / 10) * exp 3 + (9 / 10) * exp (-(1 / 3)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have he1 := exp_one_lt_d9
  have he2 := exp_one_gt_d9
  have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  have h3' : (2.7 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hm : 1 - 1 / 3 ≤ exp (-(1 / 3)) := by linarith [add_one_le_exp (-(1 / 3 : ℝ))]
  have hhalf : exp (1 / 2) < 1.66 := by
    have hsq : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    nlinarith [exp_pos (1 / 2)]
  norm_num
  nlinarith

end

end KmsRombergSchaGevp.Romberg
