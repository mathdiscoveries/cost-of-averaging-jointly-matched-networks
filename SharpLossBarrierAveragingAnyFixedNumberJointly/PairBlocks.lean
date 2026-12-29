/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import SharpLossBarrierAveragingAnyFixedNumberJointly.LogDet
public import SharpLossBarrierAveragingAnyFixedNumberJointly.SpectralChain
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlations between three models

Section 8 shows that three models cannot have all pairwise correlations at the largest pair cost.
The written proof takes a limit in the dimension `d`. This file has the inequalities at a fixed `d`
that replace it: a bound on the partial correlation by the excess of the joint cost, and a bound on
a correlation block that a second block nearly fixes.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix InnerProductSpace
open scoped MatrixOrder

section Trace

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] [DecidableEq n] in
/-- Turns squared errors into traces, where the order of matrices can be used. -/
theorem frobSq_eq_trace (X : Matrix m n ℝ) : frobSq X = (X.transpose * X).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
  exact Finset.sum_comm

omit [DecidableEq m] [DecidableEq n] in
/-- Used to pass between a correlation block and its transpose. -/
theorem frobSq_transpose (X : Matrix m n ℝ) : frobSq X.transpose = frobSq X := by
  simp only [frobSq, transpose_apply]
  exact Finset.sum_comm

omit [DecidableEq n] in
/-- Positivity of the mixed trace, needed because the product is not symmetric. -/
theorem trace_mul_nonneg_of_posDef {D Z : Matrix m m ℝ} (hD : D.PosSemidef) (hZ : Z.PosDef)
    (G : Matrix m n ℝ) : 0 ≤ (G.transpose * D * G).trace ∧ 0 ≤ (D * Z).trace := by
  constructor
  · have h := (hD.conjTranspose_mul_mul_same G).trace_nonneg
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · obtain ⟨B, -, hB⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
      hZ.isStrictlyPositive
    rw [Matrix.star_eq_conjTranspose] at hB
    have h := (hD.mul_mul_conjTranspose_same B).trace_nonneg
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hB, Matrix.trace_mul_comm] at h
    exact h

/-- Used for the inverses of the conditional covariances in Section 8. -/
theorem inv_sub_one_posSemidef {P : Matrix m m ℝ} (hP : P.PosDef) (h1 : (1 - P).PosSemidef) :
    (P⁻¹ - 1).PosSemidef := by
  have hu : IsUnit P.det := hP.det_pos.ne'.isUnit
  have hsym : (P⁻¹ - 1)ᴴ = P⁻¹ - 1 := (hP.inv.1.sub isHermitian_one)
  have h : P⁻¹ - 1 = (P⁻¹ - 1)ᴴ * P * (P⁻¹ - 1) + (1 - P) := by
    rw [hsym, sub_mul, nonsing_inv_mul P hu, one_mul, mul_sub, sub_mul, mul_nonsing_inv P hu]
    simp only [one_mul, mul_one]
    abel
  rw [h]
  exact (hP.posSemidef.conjTranspose_mul_mul_same _).add h1

end Trace

section Schur

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The Schur complement of Section 8, with the determinant that enters the joint cost. -/
theorem schur_posDef {P : Matrix m m ℝ} {Q : Matrix n n ℝ} {G : Matrix m n ℝ}
    (hM : (fromBlocks P G G.transpose Q).PosDef) :
    P.PosDef ∧ (Q - G.transpose * P⁻¹ * G).PosDef ∧
      (fromBlocks P G G.transpose Q).det = P.det * (Q - G.transpose * P⁻¹ * G).det := by
  have hP : P.PosDef := hM.submatrix (e := Sum.inl) Sum.inl_injective
  have := hP.isUnit.invertible
  have hdet : (fromBlocks P G G.transpose Q).det = P.det * (Q - G.transpose * P⁻¹ * G).det := by
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  refine ⟨hP, ?_, hdet⟩
  have h := (PosDef.fromBlocks₁₁ G Q hP).mp hM.posSemidef
  rw [conjTranspose_eq_transpose_of_trivial] at h
  refine h.posDef_iff_det_ne_zero.mpr fun h0 => ?_
  rw [h0, mul_zero] at hdet
  exact hM.det_pos.ne' hdet

/-- The partial correlation bound of Section 8 for two conditional covariances `P` and `Q`. -/
theorem frobSq_le_log_det {P : Matrix m m ℝ} {Q : Matrix n n ℝ} {G : Matrix m n ℝ}
    (hM : (fromBlocks P G G.transpose Q).PosDef) (hP1 : (1 - P).PosSemidef)
    (hQ1 : (1 - Q).PosSemidef) :
    frobSq G ≤ Real.log P.det + Real.log Q.det -
      Real.log (fromBlocks P G G.transpose Q).det := by
  obtain ⟨hP, hX, hdet⟩ := schur_posDef hM
  have hQ : Q.PosDef := hM.submatrix (e := Sum.inr) Sum.inr_injective
  set X := Q - G.transpose * P⁻¹ * G with hXdef
  have h1 := log_det_le_tangent hQ hX
  have h2 : (Q⁻¹ * X).trace = Fintype.card n - (G.transpose * P⁻¹ * G).trace -
      ((Q⁻¹ - 1) * (G.transpose * P⁻¹ * G)).trace := by
    rw [hXdef, mul_sub, nonsing_inv_mul Q hQ.det_pos.ne'.isUnit, trace_sub, trace_one, sub_mul,
      trace_sub, one_mul]
    ring
  have h3 : (G.transpose * P⁻¹ * G).trace = frobSq G + (G.transpose * (P⁻¹ - 1) * G).trace := by
    rw [frobSq_eq_trace, Matrix.mul_sub, Matrix.sub_mul, trace_sub, Matrix.mul_one]
    ring
  have h4 := (trace_mul_nonneg_of_posDef (inv_sub_one_posSemidef hP hP1) hP G).1
  have h5 : 0 ≤ ((Q⁻¹ - 1) * (G.transpose * P⁻¹ * G)).trace := by
    have h6 := (trace_mul_nonneg_of_posDef
      ((inv_sub_one_posSemidef hQ hQ1).conjTranspose_mul_mul_same G.transpose) hP.inv
      (1 : Matrix m m ℝ)).2
    have h7 : (Q⁻¹ - 1) * (G.transpose * P⁻¹ * G) = (Q⁻¹ - 1) * G.transpose * P⁻¹ * G := by
      simp only [Matrix.mul_assoc]
    rw [h7, Matrix.trace_mul_comm]
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h6
    simpa only [Matrix.mul_assoc] using h6
  rw [hdet, Real.log_mul hP.det_pos.ne' hX.det_pos.ne']
  linarith

end Schur

section Blocks

variable {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}

/-- The facts about one pair of models: both conditional covariances and the pair determinant. -/
theorem pair_block (h : (fromBlocks 1 A A.transpose 1).PosDef) :
    (1 - A.transpose * A).PosDef ∧ (1 - A * A.transpose).PosDef ∧
      (fromBlocks 1 A A.transpose 1).det = (1 - A.transpose * A).det ∧
      (fromBlocks 1 A A.transpose 1).det = (1 - A * A.transpose).det := by
  have h1 := schur_posDef h
  have h2 : (fromBlocks 1 A.transpose A.transpose.transpose 1).PosDef := by
    have h3 := h.submatrix (e := Sum.swap) Sum.swap_leftInverse.injective
    rwa [fromBlocks_submatrix_sum_swap_sum_swap] at h3
  have h4 := schur_posDef h2
  simp only [inv_one, mul_one, transpose_transpose] at h1 h4
  exact ⟨h1.2.1, h4.2.1, det_fromBlocks_one₁₁ _ _ _, det_fromBlocks_one₂₂ _ _ _⟩

/-- Used to carry errors through a correlation block, here and along the chain. -/
theorem frobSq_corr_mul_le (h : (1 - A.transpose * A).PosSemidef) (X : Matrix (Fin d) (Fin d) ℝ) :
    frobSq (A * X) ≤ frobSq X := by
  have h1 := (trace_mul_nonneg_of_posDef h PosDef.one X).1
  rw [mul_sub, sub_mul, trace_sub, mul_one] at h1
  rw [frobSq_eq_trace, frobSq_eq_trace X, transpose_mul]
  have h2 : X.transpose * A.transpose * (A * X) = X.transpose * (A.transpose * A) * X := by
    simp only [Matrix.mul_assoc]
  rw [h2]
  linarith

/-- The bound of Section 8 on the partial correlation of the second and the third model given the
first, by the excess of the joint cost over the two pair costs. -/
theorem partial_corr_le
    (h : (fromBlocks 1 (fromCols A B) (fromCols A B).transpose
      (fromBlocks 1 C C.transpose 1)).PosDef) :
    frobSq (C - A.transpose * B) ≤ Real.log (1 - A.transpose * A).det +
      Real.log (1 - B.transpose * B).det -
        Real.log (fromBlocks 1 (fromCols A B) (fromCols A B).transpose
          (fromBlocks 1 C C.transpose 1)).det := by
  obtain ⟨-, h1, h2⟩ := schur_posDef h
  have h3 : fromBlocks 1 C C.transpose 1 -
      (fromCols A B).transpose * (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * fromCols A B =
      fromBlocks (1 - A.transpose * A) (C - A.transpose * B) (C - A.transpose * B).transpose
        (1 - B.transpose * B) := by
    rw [inv_one, Matrix.mul_one, transpose_fromCols, fromRows_mul_fromCols, transpose_sub,
      transpose_mul, transpose_transpose]
    ext (i | i) (j | j) <;> simp
  rw [h3] at h1 h2
  rw [h2, det_one, one_mul]
  have hs : ∀ Y : Matrix (Fin d) (Fin d) ℝ, (1 - (1 - Y.transpose * Y)).PosSemidef := fun Y => by
    rw [sub_sub_cancel, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self Y
  exact frobSq_le_log_det h1 (hs A) (hs B)

/-- Reads positivity off in the space where the eigenvectors live. -/
theorem inner_apply_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪x, Matrix.toEuclideanLin K x⟫_ℝ := by
  have h := hK.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm] using h

/-- Replaces the limit in Section 8 that forces the third correlation to vanish. The conditional
covariance `R` has few small eigenvalues because its determinant is bounded, and on the other
eigenvectors `R * B` controls `B`. -/
theorem frobSq_le_split {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) (hR1 : (1 - R).PosSemidef)
    (hB : (1 - B * B.transpose).PosSemidef) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    frobSq B ≤ frobSq (R * B) / η ^ 2 + -Real.log R.det / -Real.log η := by
  have hlog : 0 < -Real.log η := by linarith [Real.log_neg h0 h1]
  set v := hR.1.eigenvectorBasis with hv
  set l := hR.1.eigenvalues with hl
  have hl0 : ∀ i, 0 < l i := hR.eigenvalues_pos
  have hvl : ∀ i, Matrix.toEuclideanLin R (v i) = l i • v i := fun i => by
    rw [toLpLin_apply, hR.1.mulVec_eigenvectorBasis i, WithLp.toLp_smul]
  have hsub : ∀ (X : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)),
      Matrix.toEuclideanLin (1 - X) x = x - Matrix.toEuclideanLin X x := fun X x => by
    ext s
    simp [toLpLin_apply]
  have hl1 : ∀ i, l i ≤ 1 := fun i => by
    have h := inner_apply_nonneg hR1 (v i)
    rw [hsub, hvl, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      v.orthonormal.1 i] at h
    linarith
  set c : Fin d → ℝ := fun i => ‖Matrix.toEuclideanLin B.transpose (v i)‖ ^ 2 with hc
  have hc1 : ∀ i, c i ≤ 1 := fun i => by
    have h := inner_apply_nonneg hB (v i)
    have h2 : ⟪v i, Matrix.toEuclideanLin (B * B.transpose) (v i)⟫_ℝ = c i := by
      rw [hc]; simp only
      rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin, transpose_transpose]
      congr 1
      ext s
      simp [toLpLin_apply, mulVec_mulVec]
    rw [hsub, inner_sub_right, real_inner_self_eq_norm_sq, v.orthonormal.1 i, h2] at h
    linarith
  have e1 : frobSq B = ∑ i, c i := by rw [← frobSq_transpose, frobSq_eq_sum_basis _ v]
  have e2 : frobSq (R * B) = ∑ i, l i ^ 2 * c i := by
    rw [← frobSq_transpose, frobSq_eq_sum_basis _ v]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hRt : R.transpose = R := by
      have := hR.1
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have h : Matrix.toEuclideanLin (R * B).transpose (v i) =
        l i • Matrix.toEuclideanLin B.transpose (v i) := by
      rw [← map_smul, ← hvl, transpose_mul, hRt]
      ext s
      simp [toLpLin_apply, mulVec_mulVec]
    rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e3 : -Real.log R.det = ∑ i, -Real.log (l i) := by
    rw [hR.1.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Real.log_prod fun i _ => (hl0 i).ne', Finset.sum_neg_distrib]
  rw [e1, e2, e3, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hc0 : 0 ≤ c i := sq_nonneg _
  have hli : 0 ≤ -Real.log (l i) := by linarith [Real.log_nonpos (hl0 i).le (hl1 i)]
  rcases le_or_gt η (l i) with h | h
  · have h2 : c i ≤ l i ^ 2 * c i / η ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le h 2) hc0
    exact h2.trans (le_add_of_nonneg_right (div_nonneg hli hlog.le))
  · have h2 : 1 ≤ -Real.log (l i) / -Real.log η := by
      rw [le_div_iff₀ hlog, one_mul]
      linarith [Real.log_le_log (hl0 i) h.le]
    exact ((hc1 i).trans h2).trans (le_add_of_nonneg_left (by positivity))

/-- The form of the three-model bound that Section 8 needs: if the joint cost of three models nearly
equals the sum of two pair costs around each of two centres, then the correlation of the remaining
pair is small. -/
theorem far_corr_le (hA : (fromBlocks 1 A A.transpose 1).PosDef)
    (hB : (fromBlocks 1 B B.transpose 1).PosDef) {e c η : ℝ}
    (h1 : frobSq (C - A.transpose * B) ≤ e) (h2 : frobSq (B - A * C) ≤ e)
    (hc : -Real.log (fromBlocks 1 A A.transpose 1).det ≤ c) (h0 : 0 < η) (hη : η < 1) :
    frobSq B ≤ 4 * e / η ^ 2 + c / -Real.log η := by
  obtain ⟨hA1, hA2, -, hAd⟩ := pair_block hA
  obtain ⟨-, hB2, -, -⟩ := pair_block hB
  have hlog : 0 < -Real.log η := by linarith [Real.log_neg h0 hη]
  have hR1 : (1 - (1 - A * A.transpose)).PosSemidef := by
    rw [sub_sub_cancel, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_self_mul_conjTranspose A
  have h3 := frobSq_le_split hA2 hR1 hB2.posSemidef h0 hη
  have h4 : (1 - A * A.transpose) * B = (B - A * C) + A * (C - A.transpose * B) := by
    rw [sub_mul, one_mul, mul_sub, Matrix.mul_assoc]; abel
  have h5 : ∀ X Y : Matrix (Fin d) (Fin d) ℝ, frobSq (X + Y) ≤ 2 * frobSq X + 2 * frobSq Y :=
    fun X Y => by
      simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.add_apply]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        nlinarith [sq_nonneg (X i j - Y i j)]
  have h6 : frobSq ((1 - A * A.transpose) * B) ≤ 4 * e := by
    rw [h4]
    have := h5 (B - A * C) (A * (C - A.transpose * B))
    have := frobSq_corr_mul_le hA1.posSemidef (C - A.transpose * B)
    linarith
  rw [← hAd] at h3
  exact h3.trans (add_le_add (div_le_div_of_nonneg_right h6 (by positivity))
    (div_le_div_of_nonneg_right hc hlog.le))

end Blocks

end SharpLossBarrierAveragingAnyFixedNumberJointly
