/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussScore
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Exponential moments of the score

The score has mean `-log det T / 2` under `E_T` and fluctuations of order `√d`. The bound on its
exponential moments gives the tail used in Section 3 of the written proof to remove the event on
which a marginal score is too large.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory Matrix

/-- The vector `x` with every block except block `i` replaced by zero. -/
def keepBlock {κ : Type} [DecidableEq κ] {d : ℕ} (x : κ × Fin d → ℝ) (i : κ) : κ × Fin d → ℝ :=
  fun u => if u.1 = i then x u else 0

/-- A quadratic form at one block involves only the diagonal block. -/
theorem keepBlock_quadratic {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (M : Matrix (κ × Fin d) (κ × Fin d) ℝ) (x : κ × Fin d → ℝ) (i : κ) :
    keepBlock x i ⬝ᵥ M *ᵥ keepBlock x i =
      ∑ s, ∑ t, x (i, s) * M (i, s) (i, t) * x (i, t) := by
  rw [← sum_mul_mul_eq_dotProduct]
  simp only [keepBlock, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro j _ hj; simp [hj]
  · simp

/-- `T ≤ k I` when the `k` diagonal blocks are the identity, since `T` is positive semidefinite.
This keeps the exponential moments finite. -/
theorem quadratic_le_card {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T)
    (x : κ × Fin d → ℝ) : x ⬝ᵥ T *ᵥ x ≤ Fintype.card κ * (x ⬝ᵥ x) := by
  obtain ⟨A, h1, h2, -⟩ := exists_symm_sqrt hT
  have hq : ∀ y, y ⬝ᵥ T *ᵥ y = ∑ u, (A *ᵥ y) u ^ 2 := by
    intro y
    rw [← h2]
    conv_lhs => rw [← h1]
    rw [h1, show A * A = A.transpose * A by rw [h1], ← mulVec_dotProduct_mulVec]
    simp [dotProduct, sq]
  have hx : x = ∑ i, keepBlock x i := by
    ext u; simp [keepBlock, Finset.sum_apply]
  have hb : ∀ i, keepBlock x i ⬝ᵥ T *ᵥ keepBlock x i = ∑ s, x (i, s) ^ 2 := by
    intro i
    rw [keepBlock_quadratic]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hu i s, one_apply]
    simp [sq]
  calc x ⬝ᵥ T *ᵥ x = ∑ u, (∑ i, (A *ᵥ keepBlock x i) u) ^ 2 := by
        rw [hq]
        refine Finset.sum_congr rfl fun u _ => ?_
        conv_lhs => rw [hx, mulVec_sum]
        rw [Finset.sum_apply]
    _ ≤ ∑ u, (Fintype.card κ : ℝ) * ∑ i, (A *ᵥ keepBlock x i) u ^ 2 :=
        Finset.sum_le_sum fun u _ => sq_sum_le_card_mul_sum_sq
    _ = Fintype.card κ * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [← hq, hb]
        congr 1
        rw [dotProduct, Fintype.sum_prod_type]
        simp only [sq]

/-- The logarithmic inequality behind the determinant bound. -/
theorem neg_log_le_of_half_le {y : ℝ} (hy : 1 / 2 ≤ y) :
    -Real.log y ≤ (1 - y) + 2 * (1 - y) ^ 2 := by
  have h0 : 0 < y := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos h0
  have h2 : y⁻¹ - 1 ≤ (1 - y) + 2 * (1 - y) ^ 2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h0]
    nlinarith [mul_nonneg (sq_nonneg (1 - y)) (by linarith : 0 ≤ 2 * y - 1)]
  linarith

/-- For positive definite `T` with `k` identity diagonal blocks of size `d`, and `t ≥ 0` with
`tk ≤ 1/2`, the matrix `M = I - t (T - I)` is positive definite and `−log det M ≤ 2k³dt²`.
The power `-1/2` of its determinant is the exponential moment, at `t`, of the score centered at its
mean `-log det T / 2` under `E_T`. -/
theorem posDef_and_log_det {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T) {t : ℝ}
    (ht : 0 ≤ t) (htk : t * Fintype.card κ ≤ 1 / 2) :
    (1 - t • (T - 1)).PosDef ∧
      -Real.log (1 - t • (T - 1)).det ≤
        2 * (t * Fintype.card κ) ^ 2 * (Fintype.card κ * d) := by
  set M : Matrix (κ × Fin d) (κ × Fin d) ℝ := 1 - t • (T - 1) with hM
  have hq : ∀ x, x ⬝ᵥ M *ᵥ x = (1 + t) * (x ⬝ᵥ x) - t * (x ⬝ᵥ T *ᵥ x) := by
    intro x
    simp only [hM, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    ring
  have hlow : ∀ x, (1 + t - t * Fintype.card κ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ M *ᵥ x := by
    intro x
    rw [hq]
    nlinarith [mul_le_mul_of_nonneg_left (quadratic_le_card hT hu x) ht]
  have hup : ∀ x, x ⬝ᵥ M *ᵥ x ≤ (1 + t) * (x ⬝ᵥ x) := by
    intro x
    rw [hq]
    have := hT.posSemidef.dotProduct_mulVec_nonneg x
    simp only [star_trivial] at this
    nlinarith [mul_nonneg ht this]
  have hH : M.IsHermitian := by
    have h1 := hT.isHermitian
    simp only [hM, IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, h1.eq,
      star_trivial]
  have hpd : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
    have h1 : 0 < x ⬝ᵥ x := by
      have := dotProduct_star_self_pos_iff.2 hx
      simpa using this
    have h2 := hlow x
    simp only [star_trivial]
    nlinarith [mul_pos (by linarith : 0 < 1 + t - t * (Fintype.card κ : ℝ)) h1]
  refine ⟨hpd, ?_⟩
  have hev : ∀ u, 1 - hH.eigenvalues u ≤ t * Fintype.card κ ∧
      -(t * Fintype.card κ) ≤ 1 - hH.eigenvalues u := by
    intro u
    set v : κ × Fin d → ℝ := ⇑(hH.eigenvectorBasis u) with hv
    have h1 : v ⬝ᵥ v = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 u
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      rw [← this, dotProduct]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    have h2 : v ⬝ᵥ M *ᵥ v = hH.eigenvalues u := by
      rw [hv, hH.mulVec_eigenvectorBasis, dotProduct_smul, ← hv, h1]; simp
    have h3 := hlow v
    have h4 := hup v
    rw [h1, h2] at h3 h4
    have h5 : (1 : ℝ) ≤ Fintype.card κ := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨u.1⟩
    constructor
    · nlinarith
    · nlinarith
  have htr : ∑ u, (1 - hH.eigenvalues u) = 0 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [Finset.sum_sub_distrib, ← h1, trace, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun u _ => ?_
    have h2 : T u u = 1 := by simpa using hu u.1 u.2 u.2
    simp [hM, h2]
  rw [hH.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun u _ => (hpd.eigenvalues_pos u).ne', ← Finset.sum_neg_distrib]
  calc ∑ u, -Real.log (hH.eigenvalues u)
      ≤ ∑ u, ((1 - hH.eigenvalues u) + 2 * (t * Fintype.card κ) ^ 2) := by
        refine Finset.sum_le_sum fun u _ => ?_
        obtain ⟨h1, h2⟩ := hev u
        have h3 := neg_log_le_of_half_le (y := hH.eigenvalues u) (by linarith)
        have h4 : (1 - hH.eigenvalues u) ^ 2 ≤ (t * Fintype.card κ) ^ 2 := sq_le_sq' h2 h1
        linarith
    _ = 2 * (t * Fintype.card κ) ^ 2 * (Fintype.card κ * d) := by
        rw [Finset.sum_add_distrib, htr]
        simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- The exponential moments of the score under `E_T`, for small `t`: the exponent is `t` times the
mean plus a term of order `t² d`. -/
theorem lintegral_exp_mul_score_le {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T) {t : ℝ}
    (ht : 0 ≤ t) (htk : t * Fintype.card κ ≤ 1 / 2) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * score T z)) ∂tiltLaw T ≤
      ENNReal.ofReal (Real.exp (t * (-Real.log T.det / 2) +
        (t * Fintype.card κ) ^ 2 * (Fintype.card κ * d))) := by
  obtain ⟨A, h1, h2, h3⟩ := exists_symm_sqrt hT
  obtain ⟨h4, h5⟩ := posDef_and_log_det hT hu ht htk
  have hR : Measurable fun (x : κ × Fin d → ℝ) i s => (A *ᵥ x) (i, s) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  rw [tiltLaw_eq_map hT A (by rw [h1, h2]), lintegral_map (by fun_prop) hR]
  have h6 : ∀ x : κ × Fin d → ℝ,
      ENNReal.ofReal (Real.exp (t * score T (fun i s => (A *ᵥ x) (i, s)))) =
      ENNReal.ofReal (Real.exp (t * (-Real.log T.det / 2))) *
        ENNReal.ofReal (Real.exp ((x ⬝ᵥ (1 - (1 - t • (T - 1))) *ᵥ x) / 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, score_curry, flatScore,
      sum_mul_mul_eq_dotProduct]
    congr 2
    have hu' : IsUnit A.det := h3.ne'.isUnit
    have h7 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ T *ᵥ x := by
      rw [mulVec_dotProduct_mulVec, h1, h2]
    have h8 : (A *ᵥ x) ⬝ᵥ T⁻¹ *ᵥ (A *ᵥ x) = x ⬝ᵥ x := by
      have : T⁻¹ *ᵥ (A *ᵥ x) = A⁻¹ *ᵥ x := by
        rw [mulVec_mulVec, ← h2, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul A hu',
          Matrix.mul_one]
      rw [this, show (A *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ x) = x ⬝ᵥ A.transpose *ᵥ (A⁻¹ *ᵥ x) by
        rw [dotProduct_mulVec x, vecMul_transpose], h1, mulVec_mulVec, mul_nonsing_inv A hu',
        one_mulVec]
    rw [sub_mulVec, dotProduct_sub, one_mulVec, h7, h8, sub_sub_cancel, smul_mulVec,
      dotProduct_smul, sub_mulVec, dotProduct_sub, one_mulVec, smul_eq_mul]
    ring
  simp_rw [h6]
  rw [lintegral_const_mul _ (by simp only [dotProduct, mulVec]; fun_prop),
    lintegral_exp_quadratic h4, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  linarith

/-- The tail of the score under `E_T`, by the exponential Markov inequality. Section 3 applies it
to every marginal score. -/
theorem tiltLaw_score_tail {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T) {t : ℝ}
    (ht : 0 ≤ t) (htk : t * Fintype.card κ ≤ 1 / 2) (c : ℝ) :
    tiltLaw T {z | c < score T z} ≤
      ENNReal.ofReal (Real.exp (-(t * (c - -Real.log T.det / 2)) +
        (t * Fintype.card κ) ^ 2 * (Fintype.card κ * d))) := by
  have hs : MeasurableSet {z | c < score T z} :=
    measurableSet_lt measurable_const (measurable_score T)
  calc tiltLaw T {z | c < score T z}
      = ∫⁻ z, {z | c < score T z}.indicator 1 z ∂tiltLaw T := (lintegral_indicator_one hs).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-(t * c))) *
          ENNReal.ofReal (Real.exp (t * score T z)) ∂tiltLaw T := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        by_cases hz : c < score T z
        · rw [Set.indicator_of_mem (by exact hz), Pi.one_apply, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          nlinarith [mul_nonneg ht (sub_nonneg.2 hz.le)]
        · rw [Set.indicator_of_notMem (by exact hz)]
          exact bot_le
    _ ≤ _ := by
        rw [lintegral_const_mul _ (by fun_prop)]
        refine (mul_le_mul_right (lintegral_exp_mul_score_le hT hu ht htk) _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_of_eq ?_))
        ring

end SharpLossBarrierAveragingAnyFixedNumberJointly
