/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.OpNorm
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inequalities for the logarithm of a determinant

The convexity facts for `I(T) = -log det T / (2 d)` that Section 1 of the written proof uses to
evaluate the averaged score and to shrink a matrix into the region.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix
open scoped MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- `log x ≤ x - 1` on the eigenvalues. -/
theorem log_det_le_trace {V : Matrix n n ℝ} (hV : V.PosDef) :
    Real.log V.det ≤ V.trace - Fintype.card n := by
  have h1 : V.det = ∏ i, hV.isHermitian.eigenvalues i := by
    simpa using hV.isHermitian.det_eq_prod_eigenvalues
  have h2 : V.trace = ∑ i, hV.isHermitian.eigenvalues i := by
    simpa using hV.isHermitian.trace_eq_sum_eigenvalues
  rw [h1, h2, Real.log_prod fun i _ => (hV.eigenvalues_pos i).ne']
  have h3 : (Fintype.card n : ℝ) = ∑ _i : n, 1 := by simp
  rw [h3, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (hV.eigenvalues_pos i)

/-- The tangent inequality for the concave function `log det` at `T`. -/
theorem log_det_le_tangent {T U : Matrix n n ℝ} (hT : T.PosDef) (hU : U.PosDef) :
    Real.log U.det ≤ Real.log T.det + (T⁻¹ * U).trace - Fintype.card n := by
  obtain ⟨B, hBu, hB⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hT.inv.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose] at hB
  have hV : (B * U * Bᴴ).PosDef := by
    have h := hU.conjTranspose_mul_mul_same (B := Bᴴ) (by
      rw [Matrix.mulVec_injective_iff_isUnit]
      exact hBu.star)
    simpa using h
  have hdet : (B * U * Bᴴ).det = T.det⁻¹ * U.det := by
    have h1 : T⁻¹.det = Bᴴ.det * B.det := by rw [hB, Matrix.det_mul]
    rw [Matrix.det_mul, Matrix.det_mul]
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv'] at h1
    rw [h1]; ring
  have htr : (B * U * Bᴴ).trace = (T⁻¹ * U).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hB]
  have h := log_det_le_trace hV
  rw [hdet, htr, Real.log_mul (inv_ne_zero hT.det_pos.ne') hU.det_pos.ne', Real.log_inv] at h
  linarith

omit [Fintype n] in
theorem posDef_shrink {U : Matrix n n ℝ} (hU : U.PosDef) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 + t • (U - 1)).PosDef := by
  have h : 1 + t • (U - 1) = (1 - t) • (1 : Matrix n n ℝ) + t • U := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [h]
  rcases h0.eq_or_lt with rfl | h0
  · simpa using Matrix.PosDef.one
  · exact Matrix.PosDef.posSemidef_add ((Matrix.PosSemidef.one).smul (by linarith)) (hU.smul h0)

/-- The inequality `I((1 - t) I + t U) ≤ t I(U)` of Section 1. -/
theorem log_det_shrink {U : Matrix n n ℝ} (hU : U.PosDef) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t * Real.log U.det ≤ Real.log (1 + t • (U - 1)).det := by
  have hX := posDef_shrink hU h0 h1
  set X := 1 + t • (U - 1) with hXdef
  have e1 := log_det_le_tangent hX Matrix.PosDef.one
  have e2 := log_det_le_tangent hX hU
  rw [Matrix.det_one, Real.log_one, Matrix.mul_one] at e1
  have e3 : (1 - t) * (X⁻¹).trace + t * (X⁻¹ * U).trace = Fintype.card n := by
    have h2 : (1 - t) • X⁻¹ + t • (X⁻¹ * U) = 1 := by
      have h3 : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX.det_pos.ne')
      rw [← h3]
      conv_rhs => rw [hXdef]
      rw [← hXdef, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, smul_sub,
        sub_smul, one_smul]
      abel
    have h4 := congrArg Matrix.trace h2
    rwa [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      smul_eq_mul] at h4
  have h5 : 0 ≤ 1 - t := by linarith
  nlinarith [mul_le_mul_of_nonneg_left e1 h5, mul_le_mul_of_nonneg_left e2 h0]

/-- Entries of the inverse of a matrix that is bounded below; this controls the score of a test
in terms of `b`. -/
theorem abs_inv_apply_le {V : Matrix n n ℝ} (hV : V.PosDef) {b : ℝ} (hb : 0 < b)
    (hVb : (V - b • (1 : Matrix n n ℝ)).PosSemidef) (u v : n) : |V⁻¹ u v| ≤ 1 / b := by
  set x : n → ℝ := V⁻¹ *ᵥ Pi.single v 1 with hx
  have hxv : ∀ w, x w = V⁻¹ w v := fun w => by simp [hx]
  have hVx : V *ᵥ x = Pi.single v 1 := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hV.det_pos.ne'),
      Matrix.one_mulVec]
  have h1 := hVb.dotProduct_mulVec_nonneg x
  rw [Matrix.sub_mulVec, dotProduct_sub, hVx, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  simp only [star_trivial, dotProduct_single, mul_one, dotProduct_smul, smul_eq_mul] at h1
  have h2 : ∀ w, x w ^ 2 ≤ x ⬝ᵥ x := fun w => by
    rw [dotProduct]
    simp only [← sq]
    exact Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ w)
  have h3 := h2 v
  have h4 := h2 u
  have h5 : b * x v ≤ 1 := by
    by_contra h
    push Not at h
    have : 0 < x v := by
      by_contra h'
      push Not at h'
      nlinarith
    nlinarith
  have h6 : x v ≤ 1 / b := by rw [le_div_iff₀ hb]; linarith
  have h7 : x u ^ 2 ≤ (1 / b) ^ 2 := by
    have h8 : x ⬝ᵥ x ≤ x v / b := by rw [le_div_iff₀ hb]; linarith
    calc x u ^ 2 ≤ x v / b := h4.trans h8
      _ ≤ (1 / b) / b := by gcongr
      _ = (1 / b) ^ 2 := by field_simp
  rw [← hxv]
  exact abs_le_of_sq_le_sq h7 (by positivity)

theorem abs_trace_inv_mul_le {V E : Matrix n n ℝ} (hV : V.PosDef) {b δ : ℝ} (hb : 0 < b)
    (hVb : (V - b • (1 : Matrix n n ℝ)).PosSemidef) (hE : ∀ u v, |E u v| ≤ δ) :
    |(V⁻¹ * E).trace| ≤ (Fintype.card n : ℝ) ^ 2 * (δ / b) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ u, |∑ v, V⁻¹ u v * E v u| ≤ ∑ _v : n, δ / b := by
    intro u
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [abs_mul]
    calc |V⁻¹ u v| * |E v u| ≤ 1 / b * δ :=
          mul_le_mul (abs_inv_apply_le hV hb hVb u v) (hE v u) (abs_nonneg _) (by positivity)
      _ = δ / b := by ring
  refine (Finset.sum_le_sum fun u _ => h u).trans (le_of_eq ?_)
  simp; ring

/-- The evaluation of the averaged score in Section 1, for a test `V` near `T = (1 - b) S + b I`. -/
theorem neg_log_det_le_of_test {S V : Matrix n n ℝ} (hS : S.PosSemidef) (hS1 : ∀ u, S u u = 1)
    (hV : V.PosDef) (hV1 : ∀ u, V u u = 1) {b δ : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2)
    (hVb : (V - b • (1 : Matrix n n ℝ)).PosSemidef)
    (hE : ∀ u v, |((1 - b) • S + b • (1 : Matrix n n ℝ)) u v - V u v| ≤ δ) :
    -Real.log ((1 - b) • S + b • (1 : Matrix n n ℝ)).det ≤
      -Real.log V.det + ((1 - V⁻¹) * S).trace + 3 * ((Fintype.card n : ℝ) ^ 2 * (δ / b)) := by
  set T := (1 - b) • S + b • (1 : Matrix n n ℝ) with hTdef
  have hTb : (T - b • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [hTdef, add_sub_cancel_right]
    exact hS.smul (by linarith)
  have hT : T.PosDef := Matrix.PosDef.posSemidef_add (hS.smul (by linarith))
    (Matrix.PosDef.one.smul hb)
  set E := T - V with hEdef
  have hE' : ∀ u v, |E u v| ≤ δ := hE
  have hT1 : ∀ u, T u u = 1 := fun u => by simp [hTdef, hS1]
  have hcard : ∀ {X : Matrix n n ℝ}, (∀ u, X u u = 1) → X.trace = Fintype.card n := fun h => by
    simp [Matrix.trace, h]
  have e1 := log_det_le_tangent hT hV
  have e2 : (T⁻¹ * V).trace = Fintype.card n - (T⁻¹ * E).trace := by
    have h1 : V = T - E := by rw [hEdef]; abel
    rw [h1, Matrix.mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT.det_pos.ne'),
      Matrix.trace_sub, Matrix.trace_one]
  have e3 := abs_le.mp (abs_trace_inv_mul_le hT hb hTb hE')
  have e4 := abs_le.mp (abs_trace_inv_mul_le hV hb hVb hE')
  have e5 : (Fintype.card n : ℝ) ≤ V⁻¹.trace := by
    have h1 := log_det_le_tangent hV Matrix.PosDef.one
    have h2 := log_det_le_trace hV
    rw [Matrix.det_one, Real.log_one, Matrix.mul_one] at h1
    rw [hcard hV1] at h2
    linarith
  have e6 : (1 - b) * ((1 - V⁻¹) * S).trace =
      b * (V⁻¹.trace - Fintype.card n) - (V⁻¹ * E).trace := by
    have h1 : (1 - b) • S = V + E - b • (1 : Matrix n n ℝ) := by
      rw [hEdef, hTdef]; abel
    have h2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hV.det_pos.ne')
    have h3 : (1 - b) * ((1 - V⁻¹) * S).trace = ((1 - V⁻¹) * ((1 - b) • S)).trace := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have h4 : E.trace = 0 := by rw [hEdef, Matrix.trace_sub, hcard hT1, hcard hV1, sub_self]
    rw [h3, h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_add, h2, Matrix.mul_smul,
      Matrix.mul_one]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      h4, hcard hV1]
    ring
  set X := ((1 - V⁻¹) * S).trace
  set Y := (Fintype.card n : ℝ) ^ 2 * (δ / b)
  have hY : 0 ≤ Y := by linarith [e4.1, e4.2]
  have e7 : -(2 * Y) ≤ X := by
    have : -Y ≤ (1 - b) * X := by
      rw [e6]
      have : 0 ≤ b * (V⁻¹.trace - Fintype.card n) := mul_nonneg hb.le (by linarith)
      linarith [e4.2]
    by_contra h
    push Not at h
    nlinarith
  linarith [e3.1]

end SharpLossBarrierAveragingAnyFixedNumberJointly
