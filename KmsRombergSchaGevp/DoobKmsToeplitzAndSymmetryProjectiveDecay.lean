import Mathlib

/-!
# The stationary Kac–Murdock–Szegő covariance and projective energy decay

* `kms`, `tri`: the `(n+1)×(n+1)` covariance `C_{rs} = ρ^{|r-s|}/(2Ω)` of the stationary
  Ornstein–Uhlenbeck process sampled at `n+1` slices, and its tridiagonal partner.
* `tri_mul_kms`, `kms_mul_tri`: `T C = C T = 1`.
* `tri_eq_factor`, `quadForm_tri`, `tri_posDef`, `kms_posDef`: `T = Bᵀ D B` with a unit
  lower bidiagonal `B`, so `xᵀTx = 2Ω x₀² + 2Ω/(1-ρ²) ∑ (x_{s+1} - ρx_s)²` and `C ≻ 0`.
* `det_kms`: `det C = (2Ω)^{-(n+1)} (1-ρ²)^n`.
* `bridge_not_toeplitz`: the endpoint-pinned bridge covariance is not Toeplitz.
* `proj_ge_ground`, `hasDerivAt_proj`, `projVar_nonneg`, `projVar_pos_iff`,
  `proj_decay`, `parity_selected_decay`: the projective estimator is an upper bound, decreases
  with derivative `-Var`, strictly iff two distinct energies are populated, and converges at
  the rate of the first populated excitation.
-/

open Finset Real Matrix

namespace KmsRombergSchaGevp.Kms

noncomputable section

/-! ## The KMS matrix and its tridiagonal inverse -/

/-- `ρ^{|r-s|}`. -/
def rp (ρ : ℝ) (r s : ℕ) : ℝ := if r ≤ s then ρ ^ (s - r) else ρ ^ (r - s)

theorem rp_eq_pow (ρ : ℝ) {r s e : ℕ} (h : r + e = s ∨ s + e = r) : rp ρ r s = ρ ^ e := by
  unfold rp; split_ifs with h1 <;> congr 1 <;> omega

/-- `C_{rs} = ρ^{|r-s|}/(2Ω)`. -/
def kms (n : ℕ) (Om ρ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun r s => rp ρ r s / (2 * Om)

/-- `2Ω/(1-ρ²)`. -/
def cc (Om ρ : ℝ) : ℝ := 2 * Om / (1 - ρ ^ 2)

/-- Diagonal of `T`: `2Ω/(1-ρ²)` at the two endpoints, `2Ω(1+ρ²)/(1-ρ²)` inside. -/
def diagT (n : ℕ) (Om ρ : ℝ) (i : ℕ) : ℝ := if i = 0 ∨ i = n then cc Om ρ else cc Om ρ * (1 + ρ ^ 2)

/-- Entries of the tridiagonal matrix `T`. -/
def tN (n : ℕ) (Om ρ : ℝ) (i r : ℕ) : ℝ :=
  (if r = i then diagT n Om ρ i else 0) + (if r + 1 = i then -(cc Om ρ * ρ) else 0) +
    (if i + 1 = r then -(cc Om ρ * ρ) else 0)

/-- The tridiagonal matrix `T`. -/
def tri (n : ℕ) (Om ρ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i r => tN n Om ρ i r

theorem sum_range_shift_down (n i : ℕ) (f : ℕ → ℝ) (hi : i ≤ n) :
    ∑ r ∈ range (n + 1), (if r + 1 = i then f r else 0) = if 1 ≤ i then f (i - 1) else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi0
    have : ∀ r, (r + 1 = 1 + m) ↔ r = m := fun r => by omega
    simp only [this, Finset.sum_ite_eq', Finset.mem_range]
    rw [if_pos (by omega), if_pos (by omega)]
    congr 1; omega

theorem sum_range_shift_up (n i : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (n + 1), (if i + 1 = r then f r else 0) = if i < n then f (i + 1) else 0 := by
  rw [Finset.sum_ite_eq]
  by_cases h : i < n
  · rw [if_pos h, if_pos (Finset.mem_range.2 (by omega))]
  · rw [if_neg h, if_neg (by simp only [Finset.mem_range]; omega)]

/-- The row identity behind `T C = 1`, on natural-number indices. -/
theorem row_identity (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hρ : 1 - ρ ^ 2 ≠ 0) (i j : ℕ)
    (hi : i ≤ n) (hj : j ≤ n) :
    diagT n Om ρ i * rp ρ i j + (if 1 ≤ i then -(cc Om ρ * ρ) * rp ρ (i - 1) j else 0) +
      (if i < n then -(cc Om ρ * ρ) * rp ρ (i + 1) j else 0) = if i = j then 2 * Om else 0 := by
  have hc : cc Om ρ * (1 - ρ ^ 2) = 2 * Om := by unfold cc; field_simp
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- first row
    simp only [diagT, true_or, if_true, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false,
      if_false, add_zero, show 0 < n by omega]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [rp_eq_pow ρ (e := 0) (by omega), rp_eq_pow ρ (e := 1) (by omega)]
      simp only [if_true]; linear_combination hc
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hj0
      rw [rp_eq_pow ρ (e := 1 + e) (by omega), rp_eq_pow ρ (e := e) (by omega),
        if_neg (by omega)]
      ring
  · by_cases hin : i = n
    · -- last row
      subst hin
      simp only [diagT, or_true, if_true, lt_irrefl, if_false, add_zero, show 1 ≤ i by omega]
      rcases eq_or_lt_of_le hj with rfl | hjl
      · rw [rp_eq_pow ρ (e := 0) (by omega), rp_eq_pow ρ (e := 1) (by omega), if_pos rfl]
        linear_combination hc
      · obtain ⟨e, he⟩ : ∃ e, i = j + 1 + e := ⟨i - j - 1, by omega⟩
        rw [rp_eq_pow ρ (e := 1 + e) (by omega), rp_eq_pow ρ (e := e) (by omega),
          if_neg (by omega)]
        ring
    · -- interior row
      have hil : i < n := lt_of_le_of_ne hi hin
      simp only [diagT, show ¬(i = 0 ∨ i = n) by omega, if_false, show 1 ≤ i by omega,
        if_true, hil]
      rcases lt_trichotomy i j with hij | rfl | hij
      · obtain ⟨e, rfl⟩ : ∃ e, j = i + 1 + e := ⟨j - i - 1, by omega⟩
        rw [rp_eq_pow ρ (e := 1 + e) (by omega), rp_eq_pow ρ (e := 2 + e) (by omega),
          rp_eq_pow ρ (e := e) (by omega), if_neg (by omega)]
        ring
      · rw [rp_eq_pow ρ (e := 0) (by omega), rp_eq_pow ρ (e := 1) (by omega),
          rp_eq_pow ρ (e := 1) (by omega), if_pos rfl]
        linear_combination hc
      · obtain ⟨e, he⟩ : ∃ e, i = j + 1 + e := ⟨i - j - 1, by omega⟩
        rw [rp_eq_pow ρ (e := 1 + e) (by omega), rp_eq_pow ρ (e := e) (by omega),
          rp_eq_pow ρ (e := 2 + e) (by omega), if_neg (by omega)]
        ring

theorem tri_mul_kms (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hOm : Om ≠ 0) (hρ : 1 - ρ ^ 2 ≠ 0) :
    tri n Om ρ * kms n Om ρ = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hsum := Fin.sum_univ_eq_sum_range (fun r => tN n Om ρ i r * (rp ρ r j / (2 * Om))) (n + 1)
  simp only [tri, kms]
  rw [hsum]
  simp only [tN, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 i.2),
    sum_range_shift_down n i (fun r => -(cc Om ρ * ρ) * (rp ρ r j / (2 * Om))) (by omega),
    sum_range_shift_up n i (fun r => -(cc Om ρ * ρ) * (rp ρ r j / (2 * Om)))]
  have hrow := row_identity n Om ρ hn hρ i j (by omega) (by omega)
  rw [Matrix.one_apply]
  have hij : (i = j) ↔ (i : ℕ) = j := Fin.val_inj.symm
  by_cases h : (i : ℕ) = j
  · rw [if_pos (hij.2 h)]
    rw [if_pos h] at hrow
    have : diagT n Om ρ i * rp ρ i j + (if 1 ≤ (i:ℕ) then -(cc Om ρ * ρ) * rp ρ (i - 1) j else 0) +
        (if (i:ℕ) < n then -(cc Om ρ * ρ) * rp ρ (i + 1) j else 0) = 2 * Om := hrow
    split_ifs at this ⊢ <;> field_simp <;> linarith
  · rw [if_neg (fun h' => h (hij.1 h'))]
    rw [if_neg h] at hrow
    split_ifs at hrow ⊢ <;> field_simp <;> linarith

theorem kms_mul_tri (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hOm : Om ≠ 0) (hρ : 1 - ρ ^ 2 ≠ 0) :
    kms n Om ρ * tri n Om ρ = 1 :=
  mul_eq_one_comm.1 (tri_mul_kms n Om ρ hn hOm hρ)

/-! ## Bidiagonal factorisation, positivity and determinant -/

/-- Unit lower bidiagonal `B`: `(Bx)_0 = x_0`, `(Bx)_{s+1} = x_{s+1} - ρ x_s`. -/
def bid (n : ℕ) (ρ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun r s => (if (s : ℕ) = r then 1 else 0) - (if (s : ℕ) + 1 = r then ρ else 0)

/-- Innovation variances inverted: `D = diag(2Ω, 2Ω/(1-ρ²), …)`. -/
def dN (Om ρ : ℝ) (r : ℕ) : ℝ := if r = 0 then 2 * Om else cc Om ρ

def dg (n : ℕ) (Om ρ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal fun r => dN Om ρ r

theorem factor_entry (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hρ : 1 - ρ ^ 2 ≠ 0) (i j : ℕ)
    (hi : i ≤ n) (hj : j ≤ n) :
    ∑ r ∈ range (n + 1), ((if i = r then 1 else 0) - (if i + 1 = r then ρ else 0)) * dN Om ρ r *
      ((if j = r then 1 else 0) - (if j + 1 = r then ρ else 0)) = tN n Om ρ i j := by
  have hc : cc Om ρ * (1 - ρ ^ 2) = 2 * Om := by unfold cc; field_simp
  have pt : ∀ r, ((if i = r then (1:ℝ) else 0) - (if i + 1 = r then ρ else 0)) * dN Om ρ r *
      ((if j = r then 1 else 0) - (if j + 1 = r then ρ else 0)) =
      (if i = r then (if j = r then dN Om ρ r else 0) - (if j + 1 = r then ρ * dN Om ρ r else 0)
        else 0) +
      (if i + 1 = r then (if j + 1 = r then ρ ^ 2 * dN Om ρ r else 0) -
        (if j = r then ρ * dN Om ρ r else 0) else 0) := by
    intro r; split_ifs <;> ring
  simp only [pt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_range]
  unfold tN diagT dN
  split_ifs <;> first | (exfalso; omega) | ring1 | linear_combination -hc

theorem tri_eq_factor (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hρ : 1 - ρ ^ 2 ≠ 0) :
    tri n Om ρ = (bid n ρ)ᵀ * dg n Om ρ * bid n ρ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, dg, Matrix.transpose_apply, bid, tri]
  have := Fin.sum_univ_eq_sum_range (fun r => ((if (i:ℕ) = r then (1:ℝ) else 0) -
    (if (i:ℕ) + 1 = r then ρ else 0)) * dN Om ρ r * ((if (j:ℕ) = r then 1 else 0) -
      (if (j:ℕ) + 1 = r then ρ else 0))) (n + 1)
  rw [this, factor_entry n Om ρ hn hρ i j (by omega) (by omega)]

theorem bid_lower (n : ℕ) (ρ : ℝ) : (bid n ρ).IsLowerTriangular := by
  intro i j hij
  simp only [bid]
  have h1 : (j : ℕ) ≠ i := fun h => (ne_of_gt (show i < j from hij)) (Fin.ext h)
  have h2 : (j : ℕ) + 1 ≠ i := by
    have : (i : ℕ) < j := hij
    omega
  simp [h1, h2]

theorem det_bid (n : ℕ) (ρ : ℝ) : (bid n ρ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (bid_lower n ρ)]
  simp [bid]

theorem det_tri (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hρ : 1 - ρ ^ 2 ≠ 0) :
    (tri n Om ρ).det = 2 * Om * cc Om ρ ^ n := by
  rw [tri_eq_factor n Om ρ hn hρ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_bid, dg, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [dN]

/-- `det C = (2Ω)^{-(n+1)} (1-ρ²)^n`. -/
theorem det_kms (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hOm : Om ≠ 0) (hρ : 1 - ρ ^ 2 ≠ 0) :
    (kms n Om ρ).det = (1 - ρ ^ 2) ^ n / (2 * Om) ^ (n + 1) := by
  have h := congrArg Matrix.det (kms_mul_tri n Om ρ hn hOm hρ)
  rw [Matrix.det_mul, Matrix.det_one, det_tri n Om ρ hn hρ] at h
  have hc : cc Om ρ ≠ 0 := by unfold cc; exact div_ne_zero (by simpa using hOm) hρ
  have hT : 2 * Om * cc Om ρ ^ n ≠ 0 := mul_ne_zero (by simpa using hOm) (pow_ne_zero _ hc)
  rw [eq_div_iff (pow_ne_zero _ (by simpa using hOm))]
  have : (kms n Om ρ).det = (2 * Om * cc Om ρ ^ n)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [this, cc, div_pow]; field_simp; ring

/-- The quadratic form of `T` is a weighted sum of squared innovations. -/
theorem quadForm_tri (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hρ : 1 - ρ ^ 2 ≠ 0)
    (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (tri n Om ρ *ᵥ x) = ∑ r : Fin (n + 1), dN Om ρ r * ((bid n ρ *ᵥ x) r) ^ 2 := by
  rw [tri_eq_factor n Om ρ hn hρ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, dg, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem bid_mulVec_zero (n : ℕ) (ρ : ℝ) (x : Fin (n + 1) → ℝ) : (bid n ρ *ᵥ x) 0 = x 0 := by
  simp only [Matrix.mulVec, dotProduct, bid]
  simp [Finset.sum_ite_eq']

theorem bid_mulVec_succ (n : ℕ) (ρ : ℝ) (x : Fin (n + 1) → ℝ) (s : Fin n) :
    (bid n ρ *ᵥ x) s.succ = x s.succ - ρ * x s.castSucc := by
  simp only [Matrix.mulVec, dotProduct, bid, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul]
  congr 1
  · rw [Finset.sum_eq_single s.succ]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
    · simp
  · rw [Finset.sum_eq_single s.castSucc]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; apply hb; ext; simp at h ⊢; omega
    · simp

/-- `xᵀTx = 2Ω x₀² + 2Ω/(1-ρ²) ∑_{s<n} (x_{s+1} - ρ x_s)²`. -/
theorem quadForm_tri_explicit (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hρ : 1 - ρ ^ 2 ≠ 0)
    (x : Fin (n + 1) → ℝ) :
    x ⬝ᵥ (tri n Om ρ *ᵥ x) =
      2 * Om * x 0 ^ 2 + cc Om ρ * ∑ s : Fin n, (x s.succ - ρ * x s.castSucc) ^ 2 := by
  rw [quadForm_tri n Om ρ hn hρ, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [bid_mulVec_zero, bid_mulVec_succ, dN, Fin.val_zero, if_true, Fin.val_succ,
    show ∀ s : ℕ, s + 1 ≠ 0 from fun s => by omega, if_false]

theorem tri_posDef (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hOm : 0 < Om) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (tri n Om ρ).PosDef := by
  have hρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have hc : 0 < cc Om ρ := by unfold cc; apply div_pos (by linarith); nlinarith
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [tri_eq_factor n Om ρ hn hρ]
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    rw [← Matrix.transpose_apply ((bid n ρ)ᵀ * dg n Om ρ * bid n ρ) j i]
    congr 1
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, dg,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · simp only [star_trivial]
    rw [quadForm_tri n Om ρ hn hρ]
    have hdpos : ∀ r : Fin (n + 1), 0 < dN Om ρ r := by
      intro r; unfold dN; split_ifs <;> linarith
    have hne : bid n ρ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      have hu : IsUnit (bid n ρ).det := by rw [det_bid]; exact isUnit_one
      have := congrArg (fun y => (bid n ρ)⁻¹ *ᵥ y) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this
    obtain ⟨r, hr⟩ : ∃ r, (bid n ρ *ᵥ x) r ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    have hle : dN Om ρ r * ((bid n ρ *ᵥ x) r) ^ 2 ≤
        ∑ r : Fin (n + 1), dN Om ρ r * ((bid n ρ *ᵥ x) r) ^ 2 :=
      Finset.single_le_sum (f := fun r : Fin (n + 1) => dN Om ρ r * ((bid n ρ *ᵥ x) r) ^ 2)
        (fun r _ => mul_nonneg (hdpos r).le (sq_nonneg _)) (Finset.mem_univ r)
    have : 0 < dN Om ρ r * ((bid n ρ *ᵥ x) r) ^ 2 := mul_pos (hdpos r) (by positivity)
    linarith

/-- `C = T⁻¹ ≻ 0`. -/
theorem kms_posDef (n : ℕ) (Om ρ : ℝ) (hn : 1 ≤ n) (hOm : 0 < Om) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (kms n Om ρ).PosDef := by
  have hρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have h : kms n Om ρ = (tri n Om ρ)⁻¹ :=
    (Matrix.inv_eq_right_inv (tri_mul_kms n Om ρ hn hOm.ne' hρ)).symm
  rw [h]; exact (tri_posDef n Om ρ hn hOm hρ0 hρ1).inv

/-! ## The pinned bridge is not Toeplitz -/

/-- Five slices, `Ω = ρ = 1/2`, so `C_{rs} = 2^{-|r-s|}`; boundary block
`C_BB = [[1, 1/16], [1/16, 1]]`. -/
def bb : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 16; 1 / 16, 1]

def bbInv : Matrix (Fin 2) (Fin 2) ℝ := !![256 / 255, -16 / 255; -16 / 255, 256 / 255]

theorem bb_mul_bbInv : bb * bbInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bb, bbInv, Matrix.mul_apply] <;> norm_num

theorem bbInv_eq : bb⁻¹ = bbInv := Matrix.inv_eq_right_inv bb_mul_bbInv

/-- Conditional covariance of the interior given the two endpoints:
`C_II - C_IB C_BB⁻¹ C_BI`, with `C_{rs} = rp (1/2) r s / (2·(1/2))`. -/
def bridge (s s' : ℕ) : ℝ :=
  rp (1 / 2) s s' / (2 * (1 / 2)) -
    ∑ a : Fin 2, ∑ b : Fin 2, rp (1 / 2) s (![0, 4] a) / (2 * (1 / 2)) * bb⁻¹ a b *
      (rp (1 / 2) (![0, 4] b) s' / (2 * (1 / 2)))

theorem bridge_eq_kms (s s' : Fin 5) :
    bridge s s' = kms 4 (1 / 2) (1 / 2) s s' - ∑ a : Fin 2, ∑ b : Fin 2,
      kms 4 (1 / 2) (1 / 2) s (![0, 4] a) * bb⁻¹ a b * kms 4 (1 / 2) (1 / 2) (![0, 4] b) s' := by
  simp only [bridge, kms, Fin.sum_univ_two]
  simp

theorem bridge_one_one : bridge 1 1 = 189 / 255 := by
  simp only [bridge, bbInv_eq, bbInv, rp, Fin.sum_univ_two]
  norm_num

theorem bridge_two_two : bridge 2 2 = 225 / 255 := by
  simp only [bridge, bbInv_eq, bbInv, rp, Fin.sum_univ_two]
  norm_num

theorem kms_toeplitz (n : ℕ) (Om ρ : ℝ) (r s : Fin (n + 1)) (h : (r : ℕ) + 1 ≤ n)
    (h' : (s : ℕ) + 1 ≤ n) :
    kms n Om ρ ⟨r + 1, by omega⟩ ⟨s + 1, by omega⟩ = kms n Om ρ r s := by
  simp only [kms, rp]
  split_ifs <;> first | omega | (congr 2; omega)

/-- The bridge covariance has non-constant diagonal, hence is not Toeplitz. -/
theorem bridge_not_toeplitz : bridge 1 1 ≠ bridge 2 2 := by
  rw [bridge_one_one, bridge_two_two]; norm_num

/-! ## Projective energy -/

variable {N : ℕ}

/-- `Z(β) = ∑ c_k e^{-βE_k}`. -/
def zf (E c : Fin N → ℝ) (β : ℝ) : ℝ := ∑ k, c k * exp (-β * E k)

/-- `∑ c_k E_k e^{-βE_k}`. -/
def nf (E c : Fin N → ℝ) (β : ℝ) : ℝ := ∑ k, c k * E k * exp (-β * E k)

/-- `∑ c_k E_k² e^{-βE_k}`. -/
def sf (E c : Fin N → ℝ) (β : ℝ) : ℝ := ∑ k, c k * E k ^ 2 * exp (-β * E k)

/-- `E_proj(β) = ⟨Φ|He^{-βH}|Φ⟩/⟨Φ|e^{-βH}|Φ⟩`. -/
def proj (E c : Fin N → ℝ) (β : ℝ) : ℝ := nf E c β / zf E c β

/-- `Var_{p(β)}(E)`. -/
def projVar (E c : Fin N → ℝ) (β : ℝ) : ℝ := sf E c β / zf E c β - proj E c β ^ 2

theorem zf_pos (E c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k) (i0 : Fin N) (h0 : 0 < c i0) (β : ℝ) :
    0 < zf E c β := by
  have hle : c i0 * exp (-β * E i0) ≤ zf E c β :=
    Finset.single_le_sum (f := fun k => c k * exp (-β * E k))
      (fun k _ => mul_nonneg (hc k) (exp_pos _).le) (Finset.mem_univ i0)
  have : 0 < c i0 * exp (-β * E i0) := mul_pos h0 (exp_pos _)
  linarith

/-- Variational upper bound: `E_proj(β) ≥ E_0`. -/
theorem proj_ge_ground (E c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k) (i0 : Fin N) (h0 : 0 < c i0)
    (hE : ∀ k, E i0 ≤ E k) (β : ℝ) : E i0 ≤ proj E c β := by
  unfold proj
  rw [le_div_iff₀ (zf_pos E c hc i0 h0 β), zf, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    have := mul_le_mul_of_nonneg_right (hE k) (mul_nonneg (hc k) (exp_pos (-β * E k)).le)
    nlinarith [this]

theorem hasDerivAt_zf (E c : Fin N → ℝ) (β : ℝ) : HasDerivAt (zf E c) (-nf E c β) β := by
  unfold zf nf
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((hasDerivAt_id β).neg.mul_const (E k)).exp.const_mul (c k)
  convert h using 1
  · funext x; simp
  · simp; ring

theorem hasDerivAt_nf (E c : Fin N → ℝ) (β : ℝ) : HasDerivAt (nf E c) (-sf E c β) β := by
  unfold nf sf
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h := ((hasDerivAt_id β).neg.mul_const (E k)).exp.const_mul (c k * E k)
  convert h using 1
  · funext x; simp
  · simp; ring

/-- `dE_proj/dβ = -Var_{p(β)}(E)`. -/
theorem hasDerivAt_proj (E c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k) (i0 : Fin N) (h0 : 0 < c i0)
    (β : ℝ) : HasDerivAt (proj E c) (-projVar E c β) β := by
  have hz := zf_pos E c hc i0 h0 β
  have := (hasDerivAt_nf E c β).div (hasDerivAt_zf E c β) hz.ne'
  unfold proj projVar
  convert this using 1
  unfold proj
  field_simp
  ring

/-- `Z·S - N² = ½ ∑_{k,l} w_k w_l (E_k - E_l)²` with `w_k = c_k e^{-βE_k}`. -/
theorem var_pair_identity (E c : Fin N → ℝ) (β : ℝ) :
    2 * (zf E c β * sf E c β - nf E c β ^ 2) =
      ∑ k, ∑ l, (c k * exp (-β * E k)) * (c l * exp (-β * E l)) * (E k - E l) ^ 2 := by
  unfold zf sf nf
  have : ∀ k l, (c k * exp (-β * E k)) * (c l * exp (-β * E l)) * (E k - E l) ^ 2 =
      (c k * exp (-β * E k)) * (c l * E l ^ 2 * exp (-β * E l)) +
      (c k * E k ^ 2 * exp (-β * E k)) * (c l * exp (-β * E l)) -
      2 * ((c k * E k * exp (-β * E k)) * (c l * E l * exp (-β * E l))) := by
    intro k l; ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

theorem projVar_eq (E c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k) (i0 : Fin N) (h0 : 0 < c i0) (β : ℝ) :
    projVar E c β = (∑ k, ∑ l, (c k * exp (-β * E k)) * (c l * exp (-β * E l)) *
      (E k - E l) ^ 2) / (2 * zf E c β ^ 2) := by
  have hz := zf_pos E c hc i0 h0 β
  rw [← var_pair_identity]
  unfold projVar proj
  field_simp

theorem projVar_nonneg (E c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k) (i0 : Fin N) (h0 : 0 < c i0)
    (β : ℝ) : 0 ≤ projVar E c β := by
  rw [projVar_eq E c hc i0 h0]
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (hc k) (exp_pos _).le) (mul_nonneg (hc l) (exp_pos _).le))
      (sq_nonneg _)

/-- The estimator decreases strictly iff the trial state populates two distinct energies. -/
theorem projVar_pos_iff (E c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k) (i0 : Fin N) (h0 : 0 < c i0)
    (β : ℝ) : 0 < projVar E c β ↔ ∃ k l, 0 < c k ∧ 0 < c l ∧ E k ≠ E l := by
  have hz := zf_pos E c hc i0 h0 β
  have hterm : ∀ k l, 0 ≤ (c k * exp (-β * E k)) * (c l * exp (-β * E l)) * (E k - E l) ^ 2 :=
    fun k l => mul_nonneg (mul_nonneg (mul_nonneg (hc k) (exp_pos _).le)
      (mul_nonneg (hc l) (exp_pos _).le)) (sq_nonneg _)
  rw [projVar_eq E c hc i0 h0, div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have : ∀ k l, (c k * exp (-β * E k)) * (c l * exp (-β * E l)) * (E k - E l) ^ 2 = 0 := by
      intro k l
      rcases (hc k).eq_or_lt with hk | hk
      · rw [← hk]; ring
      rcases (hc l).eq_or_lt with hl | hl
      · rw [← hl]; ring
      rw [hn k l hk hl]; ring
    rw [Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => this k l] at h
    exact lt_irrefl _ h
  · rintro ⟨k, l, hk, hl, hkl⟩
    have hpos : 0 < (c k * exp (-β * E k)) * (c l * exp (-β * E l)) * (E k - E l) ^ 2 := by
      have : (E k - E l) ^ 2 > 0 := by
        have : E k - E l ≠ 0 := sub_ne_zero.2 hkl
        positivity
      have := mul_pos hk (exp_pos (-β * E k))
      have := mul_pos hl (exp_pos (-β * E l))
      positivity
    have h1 : (c k * exp (-β * E k)) * (c l * exp (-β * E l)) * (E k - E l) ^ 2 ≤
        ∑ l', (c k * exp (-β * E k)) * (c l' * exp (-β * E l')) * (E k - E l') ^ 2 :=
      Finset.single_le_sum (f := fun l' => (c k * exp (-β * E k)) * (c l' * exp (-β * E l')) *
        (E k - E l') ^ 2) (fun l' _ => hterm k l') (Finset.mem_univ l)
    have h2 : ∑ l', (c k * exp (-β * E k)) * (c l' * exp (-β * E l')) * (E k - E l') ^ 2 ≤
        ∑ k', ∑ l', (c k' * exp (-β * E k')) * (c l' * exp (-β * E l')) * (E k' - E l') ^ 2 :=
      Finset.single_le_sum (f := fun k' => ∑ l', (c k' * exp (-β * E k')) *
        (c l' * exp (-β * E l')) * (E k' - E l') ^ 2)
        (fun k' _ => Finset.sum_nonneg fun l' _ => hterm k' l') (Finset.mem_univ k)
    linarith

/-- Two-sided decay: if every populated excited level lies at least `Δ` above `E_0`, then
`0 ≤ E_proj(β) - E_0 ≤ (∑ c_k (E_k - E_0)/c_0) e^{-βΔ}` for `β ≥ 0`. -/
theorem proj_decay (E c : Fin N → ℝ) (hc : ∀ k, 0 ≤ c k) (i0 : Fin N) (h0 : 0 < c i0)
    (hE : ∀ k, E i0 ≤ E k) (Δ : ℝ)
    (hgap : ∀ k, 0 < c k → E i0 < E k → E i0 + Δ ≤ E k) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ proj E c β - E i0 ∧
      proj E c β - E i0 ≤ (∑ k, c k * (E k - E i0)) / c i0 * exp (-β * Δ) := by
  have hz := zf_pos E c hc i0 h0 β
  refine ⟨by linarith [proj_ge_ground E c hc i0 h0 hE β], ?_⟩
  have hdiff : proj E c β - E i0 = (∑ k, c k * (E k - E i0) * exp (-β * E k)) / zf E c β := by
    unfold proj
    rw [eq_div_iff hz.ne', sub_mul, div_mul_cancel₀ _ hz.ne', zf, nf, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnum : ∑ k, c k * (E k - E i0) * exp (-β * E k) ≤
      (∑ k, c k * (E k - E i0)) * exp (-β * (E i0 + Δ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have hnn : 0 ≤ c k * (E k - E i0) := mul_nonneg (hc k) (by linarith [hE k])
    rcases (hc k).eq_or_lt with hk | hk
    · rw [← hk]; simp
    rcases (hE k).eq_or_lt with he | he
    · rw [← he]; simp
    have hle : exp (-β * E k) ≤ exp (-β * (E i0 + Δ)) := by
      rw [exp_le_exp]; nlinarith [hgap k hk he]
    exact mul_le_mul_of_nonneg_left hle hnn
  have hden : c i0 * exp (-β * E i0) ≤ zf E c β :=
    Finset.single_le_sum (f := fun k => c k * exp (-β * E k))
      (fun k _ => mul_nonneg (hc k) (exp_pos _).le) (Finset.mem_univ i0)
  have hS : 0 ≤ ∑ k, c k * (E k - E i0) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (by linarith [hE k])
  rw [hdiff]
  have hsplit : exp (-β * (E i0 + Δ)) = exp (-β * E i0) * exp (-β * Δ) := by
    rw [← exp_add]; ring_nf
  calc (∑ k, c k * (E k - E i0) * exp (-β * E k)) / zf E c β
      ≤ (∑ k, c k * (E k - E i0)) * exp (-β * (E i0 + Δ)) / zf E c β :=
        div_le_div_of_nonneg_right hnum hz.le
    _ ≤ (∑ k, c k * (E k - E i0)) * exp (-β * (E i0 + Δ)) / (c i0 * exp (-β * E i0)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos h0 (exp_pos _)) hden
    _ = (∑ k, c k * (E k - E i0)) / c i0 * exp (-β * Δ) := by
        rw [hsplit]; field_simp

/-- Parity selection: for sorted levels `E_0 < E_1 ≤ E_2 ≤ …` and a trial state orthogonal to
the first excited level (`c_1 = 0`), the decay rate is `E_2 - E_0` instead of `E_1 - E_0`. -/
theorem parity_selected_decay (E c : Fin (N + 3) → ℝ) (hc : ∀ k, 0 ≤ c k) (h0 : 0 < c 0)
    (hmono : Monotone E) (hc1 : c 1 = 0) (β : ℝ) (hβ : 0 ≤ β) :
    0 ≤ proj E c β - E 0 ∧
      proj E c β - E 0 ≤ (∑ k, c k * (E k - E 0)) / c 0 * exp (-β * (E 2 - E 0)) := by
  refine proj_decay E c hc 0 h0 (fun k => hmono (Fin.zero_le k)) (E 2 - E 0) ?_ β hβ
  intro k hk hEk
  have hk0 : k ≠ 0 := by rintro rfl; exact lt_irrefl _ hEk
  have hk1 : k ≠ 1 := by rintro rfl; rw [hc1] at hk; exact lt_irrefl _ hk
  have h2k : (2 : Fin (N + 3)) ≤ k := by
    rw [Fin.le_def]
    have h0' : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
    have h1' : (k : ℕ) ≠ 1 := fun h => hk1 (Fin.ext (by simpa using h))
    simp only [Fin.val_two]
    omega
  linarith [hmono h2k]

end

end KmsRombergSchaGevp.Kms
