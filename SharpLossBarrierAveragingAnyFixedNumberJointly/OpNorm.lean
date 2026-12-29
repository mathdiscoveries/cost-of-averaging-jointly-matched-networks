/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Kernel
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The deterministic loss depends on the layer matrices in a Lipschitz way

Section 4 of the written proof uses that every factor `K_p(S)` has operator norm at most `1`, and
that a small change of the layer matrices in operator norm changes `f_p` by a comparable amount.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

section Norms

variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n]
  [DecidableEq l]

omit [DecidableEq m] in
/-- The operator norm bound in coordinates, which is the form used for all estimates here. -/
theorem sum_sq_mulVec_le (A : Matrix m n ℝ) (v : n → ℝ) :
    ∑ i, (A *ᵥ v) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, v j ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simpa [Real.norm_eq_abs, sq_abs] using h2

omit [DecidableEq m] in
theorem opNorm_le_of_sum_sq (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v : n → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ C ^ 2 * ∑ j, v j ^ 2) : ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  have h1 := h x.ofLp
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Real.norm_eq_abs, sq_abs] using h1

omit [DecidableEq m] [DecidableEq n] [DecidableEq l] in
theorem frobSq_nonneg (A : Matrix m n ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq m] [DecidableEq l] in
theorem frobSq_mul_le (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    frobSq (A * B) ≤ ‖A‖ ^ 2 * frobSq B := by
  rw [frobSq, frobSq, Finset.sum_comm, Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  exact sum_sq_mulVec_le A fun j => B j t

omit [DecidableEq m] in
/-- The operator norm is at most the Frobenius norm; used to pass from entrywise bounds to the
operator norm. -/
theorem opNorm_sq_le_frobSq (A : Matrix m n ℝ) : ‖A‖ ^ 2 ≤ frobSq A := by
  have h : ‖A‖ ≤ Real.sqrt (frobSq A) := by
    refine opNorm_le_of_sum_sq A (Real.sqrt_nonneg _) fun v => ?_
    rw [Real.sq_sqrt (frobSq_nonneg A), frobSq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  calc ‖A‖ ^ 2 ≤ Real.sqrt (frobSq A) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = frobSq A := Real.sq_sqrt (frobSq_nonneg A)

omit [DecidableEq m] in
theorem frobSq_le_card_mul (A : Matrix m n ℝ) : frobSq A ≤ Fintype.card n * ‖A‖ ^ 2 := by
  have h := frobSq_mul_le A (1 : Matrix n n ℝ)
  have h1 : frobSq (1 : Matrix n n ℝ) = Fintype.card n := by
    simp [frobSq, Matrix.one_apply, ite_pow]
  rw [Matrix.mul_one, h1] at h
  linarith

omit [DecidableEq m] [DecidableEq n] in
theorem frobSq_sub_le (A B : Matrix m n ℝ) :
    |frobSq A - frobSq B| ≤ Real.sqrt (frobSq (A - B)) * Real.sqrt (frobSq (A + B)) := by
  have h : frobSq A - frobSq B = ∑ x : m × n, (A - B) x.1 x.2 * (A + B) x.1 x.2 := by
    rw [Fintype.sum_prod_type, frobSq, frobSq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sub_apply, Matrix.add_apply]
    ring
  have h2 : ∀ C : Matrix m n ℝ, frobSq C = ∑ x : m × n, C x.1 x.2 ^ 2 := fun C => by
    rw [Fintype.sum_prod_type, frobSq]
  rw [h, ← Real.sqrt_mul (frobSq_nonneg _), h2, h2]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

end Norms

section Blocks

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

omit [DecidableEq κ] in
theorem blockColumn_isometry (w : κ → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    (blockColumn (d := d) w).transpose * blockColumn (d := d) w = 1 := by
  ext s t
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, blockColumn, Matrix.of_apply, Matrix.one_apply]
  by_cases h : s = t
  · subst h
    simp [← sq, hw]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : x = s
    · subst h1; simp [h]
    · simp [h1]

omit [DecidableEq κ] in
theorem opNorm_blockColumn_le (w : κ → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    ‖blockColumn (d := d) w‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (blockColumn (d := d) w)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, blockColumn_isometry w hw] at h
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  nlinarith [norm_nonneg (blockColumn (d := d) w)]

theorem opNorm_transpose {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A.transpose‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- A stack `[w_1 B_1, …, w_k B_k]` of isometries is a contraction when `∑ w_i² = 1`. This is the
bound `K_p(S) ≤ I` of Section 4. -/
theorem opNorm_scaleGram_le {S : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hS : S.PosSemidef)
    (hU : UnitBlocks S) (w : κ → ℝ) (hw : ∑ i, w i ^ 2 = 1) : ‖scaleGram w S‖ ≤ 1 := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hU ⊢
  set X : Matrix (κ × Fin d) (κ × Fin d) ℝ := Matrix.of fun x y => B x y * w y.1 with hX
  have hK : scaleGram w (B.transpose * B) = X.transpose * X := by
    ext x y
    simp only [scaleGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hX,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hX1 : ‖X‖ ≤ 1 := by
    refine opNorm_le_of_sum_sq X zero_le_one fun v => ?_
    have h1 : ∀ x, (X *ᵥ v) x ^ 2 ≤ ∑ i, (∑ s, B x (i, s) * v (i, s)) ^ 2 := by
      intro x
      have h2 : (X *ᵥ v) x = ∑ i, w i * ∑ s, B x (i, s) * v (i, s) := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hX, Matrix.of_apply]
        ring
      rw [h2]
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w
        fun i => ∑ s, B x (i, s) * v (i, s)
      rwa [hw, one_mul] at h3
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_comm, one_pow, one_mul, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    have h4 : ∀ x, (∑ s, B x (i, s) * v (i, s)) ^ 2 =
        ∑ s, ∑ t, B x (i, s) * B x (i, t) * (v (i, s) * v (i, t)) := by
      intro x
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [h4]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    have h5 : ∀ t, ∑ x, B x (i, s) * B x (i, t) * (v (i, s) * v (i, t)) =
        (1 : Matrix (Fin d) (Fin d) ℝ) s t * (v (i, s) * v (i, t)) := by
      intro t
      rw [← hU i s t, Matrix.mul_apply, Finset.sum_mul]
      rfl
    simp only [h5, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, sq]
  rw [hK, ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg X]

theorem opNorm_scaleGram_sub_le (S S' : Matrix (κ × Fin d) (κ × Fin d) ℝ) (w : κ → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) : ‖scaleGram w S - scaleGram w S'‖ ≤ ‖S - S'‖ := by
  have hD : ‖(Matrix.diagonal fun x : κ × Fin d => w x.1)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
    rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hw]
    exact Finset.single_le_sum (f := fun i => w i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ x.1)
  have h : scaleGram w S - scaleGram w S' = (Matrix.diagonal fun x : κ × Fin d => w x.1) *
      (S - S') * Matrix.diagonal fun x : κ × Fin d => w x.1 := by
    ext x y
    simp only [scaleGram, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    ring
  rw [h]
  calc _ ≤ ‖(Matrix.diagonal fun x : κ × Fin d => w x.1)‖ * ‖S - S'‖ *
        ‖(Matrix.diagonal fun x : κ × Fin d => w x.1)‖ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖S - S'‖ * 1 := by gcongr
    _ = ‖S - S'‖ := by ring

theorem opNorm_gramChain_le {B : Matrix (κ × Fin d) (Fin d) ℝ} (hB : ‖B‖ ≤ 1) (m : ℕ)
    (K : Fin m → Matrix (κ × Fin d) (κ × Fin d) ℝ) (hK : ∀ j, ‖K j‖ ≤ 1) :
    ‖gramChain B m K‖ ≤ 1 := by
  induction m with
  | zero => exact hB
  | succ m ih =>
    rw [gramChain]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hK _)).trans (ih _ fun j => hK _)

/-- The telescoping estimate for a product of contractions. -/
theorem opNorm_gramChain_sub_le {B : Matrix (κ × Fin d) (Fin d) ℝ} (hB : ‖B‖ ≤ 1) (m : ℕ)
    (K K' : Fin m → Matrix (κ × Fin d) (κ × Fin d) ℝ) (hK : ∀ j, ‖K j‖ ≤ 1)
    (hK' : ∀ j, ‖K' j‖ ≤ 1) :
    ‖gramChain B m K - gramChain B m K'‖ ≤ ∑ j, ‖K j - K' j‖ := by
  induction m with
  | zero => simp [gramChain]
  | succ m ih =>
    rw [gramChain, gramChain, Fin.sum_univ_castSucc]
    set U := gramChain B m fun j => K j.castSucc
    set V := gramChain B m fun j => K' j.castSucc
    have h : K (Fin.last m) * U - K' (Fin.last m) * V =
        K (Fin.last m) * (U - V) + (K (Fin.last m) - K' (Fin.last m)) * V := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [h]
    have h1 : ‖K (Fin.last m) * (U - V)‖ ≤ ∑ j : Fin m, ‖K j.castSucc - K' j.castSucc‖ := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      refine le_trans ?_ (ih (fun j => K j.castSucc) (fun j => K' j.castSucc) (fun j => hK _)
        fun j => hK' _)
      exact mul_le_of_le_one_left (norm_nonneg _) (hK _)
    have h2 : ‖(K (Fin.last m) - K' (Fin.last m)) * V‖ ≤ ‖K (Fin.last m) - K' (Fin.last m)‖ := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg _) (opNorm_gramChain_le hB m _ fun j => hK' _)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

variable {L : ℕ} {S S' : Fin L → Matrix (κ × Fin d) (κ × Fin d) ℝ}

theorem opNorm_meanMap_le (hS : ∀ j, (S j).PosSemidef) (hU : ∀ j, UnitBlocks (S j)) (w : κ → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) : ‖meanMap S w‖ ≤ 1 := by
  rw [meanMap]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [opNorm_transpose]
  exact (mul_le_of_le_one_left (norm_nonneg _) (opNorm_blockColumn_le w hw)).trans
    (opNorm_gramChain_le (opNorm_blockColumn_le w hw) L _ fun j =>
      opNorm_scaleGram_le (hS j) (hU j) w hw)

/-- The Lipschitz bound for `f_p` that Section 4 uses to replace the matrices of a matching by
nearby matrices of the region, uniformly in the coefficients. -/
theorem meanLoss_sub_le (hS : ∀ j, (S j).PosSemidef) (hU : ∀ j, UnitBlocks (S j))
    (hS' : ∀ j, (S' j).PosSemidef) (hU' : ∀ j, UnitBlocks (S' j)) (w : κ → ℝ)
    (hw : ∑ i, w i ^ 2 = 1) (hd : 1 ≤ d) :
    |meanLoss S w - meanLoss S' w| ≤ 4 * ∑ j, ‖S j - S' j‖ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA := opNorm_blockColumn_le (d := d) w hw
  set Δ := ∑ j, ‖S j - S' j‖ with hΔ
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : ‖meanMap S w - meanMap S' w‖ ≤ Δ := by
    rw [meanMap, meanMap, ← Matrix.mul_sub]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [opNorm_transpose]
    refine (mul_le_of_le_one_left (norm_nonneg _) hA).trans ?_
    refine (opNorm_gramChain_sub_le hA L _ _ (fun j => opNorm_scaleGram_le (hS j) (hU j) w hw)
      fun j => opNorm_scaleGram_le (hS' j) (hU' j) w hw).trans ?_
    exact Finset.sum_le_sum fun j _ => opNorm_scaleGram_sub_le _ _ w hw
  have hone : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  have h2 : ‖(1 - meanMap S w) + (1 - meanMap S' w)‖ ≤ 4 := by
    have a1 := norm_sub_le (1 : Matrix (Fin d) (Fin d) ℝ) (meanMap S w)
    have a2 := norm_sub_le (1 : Matrix (Fin d) (Fin d) ℝ) (meanMap S' w)
    have a3 := opNorm_meanMap_le hS hU w hw
    have a4 := opNorm_meanMap_le hS' hU' w hw
    exact (norm_add_le _ _).trans (by linarith)
  have h3 : ‖(1 - meanMap S w) - (1 - meanMap S' w)‖ ≤ Δ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact h1
  have h4 := frobSq_sub_le (1 - meanMap S w) (1 - meanMap S' w)
  have h5 : Real.sqrt (frobSq ((1 - meanMap S w) - (1 - meanMap S' w))) ≤ Real.sqrt d * Δ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hd0.le]
    refine (frobSq_le_card_mul _).trans ?_
    rw [Fintype.card_fin]
    gcongr
  have h6 : Real.sqrt (frobSq ((1 - meanMap S w) + (1 - meanMap S' w))) ≤ Real.sqrt d * 4 := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hd0.le]
    refine (frobSq_le_card_mul _).trans ?_
    rw [Fintype.card_fin]
    gcongr
  rw [meanLoss, meanLoss, ← sub_div, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  calc _ ≤ (Real.sqrt d * Δ) * (Real.sqrt d * 4) :=
        h4.trans (mul_le_mul h5 h6 (Real.sqrt_nonneg _) (by positivity))
    _ = 4 * Δ * (Real.sqrt d * Real.sqrt d) := by ring
    _ = 4 * Δ * d := by rw [Real.mul_self_sqrt hd0.le]

end Blocks

end SharpLossBarrierAveragingAnyFixedNumberJointly
