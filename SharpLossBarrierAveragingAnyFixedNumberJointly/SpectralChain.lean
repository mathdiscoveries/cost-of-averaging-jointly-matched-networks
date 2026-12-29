/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Kernel
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular values of a chain of positive definite matrices

Section 6 bounds products of singular values of the averaged map by products of leading eigenvalues,
through exterior powers. This file replaces that step. The chain starts from the images of the right
singular vectors, and the Gram-Schmidt process after each factor makes the chain triangular. Every
singular value is then at most a product of diagonal entries, one from each factor.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix InnerProductSpace

section Step

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}

/-- Triangularity of the Gram-Schmidt process, from the side of the input vectors. -/
theorem sub_gramSchmidt_mem (f : Fin d → E) (i : Fin d) :
    f i - gramSchmidt ℝ f i ∈ Submodule.span ℝ (f '' Set.Iio i) := by
  rw [gramSchmidt_def ℝ f i, sub_sub_cancel, ← span_gramSchmidt_Iio ℝ f i]
  refine Submodule.sum_mem _ fun j hj => ?_
  have h : Submodule.span ℝ {gramSchmidt ℝ f j} ≤
      Submodule.span ℝ (gramSchmidt ℝ f '' Set.Iio i) :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  exact h (Submodule.starProjection_apply_mem _ _)

/-- Triangularity again, from the side of the output vectors. -/
theorem inner_gramSchmidt_eq_zero (f : Fin d → E) (i : Fin d) {w : E}
    (hw : w ∈ Submodule.span ℝ (f '' Set.Iio i)) : ⟪gramSchmidt ℝ f i, w⟫_ℝ = 0 := by
  rw [← span_gramSchmidt_Iio ℝ f i] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact gramSchmidt_orthogonal ℝ f (ne_of_gt hj)
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul a x _ hx => rw [real_inner_smul_right, hx, mul_zero]

/-- One factor of the chain. This takes the place of the exterior powers in Section 6. -/
theorem norm_gramSchmidt_map (A : E →ₗ[ℝ] E) {f : Fin d → E} (hf : LinearIndependent ℝ f)
    (hAf : LinearIndependent ℝ (A ∘ f)) (i : Fin d) :
    ‖gramSchmidt ℝ (A ∘ f) i‖ = ‖gramSchmidt ℝ f i‖ *
      ⟪gramSchmidtNormed ℝ (A ∘ f) i, A (gramSchmidtNormed ℝ f i)⟫_ℝ := by
  have h0 : ‖gramSchmidt ℝ f i‖ ≠ 0 := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hf)
  have h1 : ‖gramSchmidt ℝ (A ∘ f) i‖ ≠ 0 := norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hAf)
  have h2 : A (f i) - gramSchmidt ℝ (A ∘ f) i ∈ Submodule.span ℝ ((A ∘ f) '' Set.Iio i) :=
    sub_gramSchmidt_mem (A ∘ f) i
  have h3 : A (f i) - A (gramSchmidt ℝ f i) ∈ Submodule.span ℝ ((A ∘ f) '' Set.Iio i) := by
    rw [← map_sub, Set.image_comp, Submodule.span_image]
    exact Submodule.mem_map_of_mem (sub_gramSchmidt_mem f i)
  have h4 := inner_gramSchmidt_eq_zero (A ∘ f) i h2
  have h5 := inner_gramSchmidt_eq_zero (A ∘ f) i h3
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h4
  rw [inner_sub_right] at h5
  have h6 : ⟪gramSchmidt ℝ (A ∘ f) i, A (gramSchmidt ℝ f i)⟫_ℝ =
      ‖gramSchmidt ℝ (A ∘ f) i‖ ^ 2 := by linarith
  simp only [gramSchmidtNormed, map_smul, real_inner_smul_left, real_inner_smul_right, h6,
    RCLike.ofReal_real_eq_id, id_eq]
  field_simp

end Step

section Chain

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Needed so that the Gram-Schmidt process never stops early. -/
theorem linearIndependent_gramChain {L : ℕ} {K : Fin L → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {A : Matrix ι (Fin d) ℝ} {y : Fin d → EuclideanSpace ℝ (Fin d)}
    (hy : LinearIndependent ℝ fun i => Matrix.toEuclideanLin A (y i)) :
    LinearIndependent ℝ fun i => Matrix.toEuclideanLin (gramChain A L K) (y i) := by
  induction L with
  | zero => exact hy
  | succ L ih =>
    have h := ih (fun j => hK j.castSucc)
    have hinj : LinearMap.ker (Matrix.toEuclideanLin (K (Fin.last L))) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have h1 : K (Fin.last L) *ᵥ WithLp.ofLp x = 0 := by
        rw [toLpLin_apply] at hx
        simpa using congrArg WithLp.ofLp hx
      by_contra hne
      have h2 := (hK (Fin.last L)).dotProduct_mulVec_pos (x := WithLp.ofLp x)
        (fun h => hne (by ext t; exact congrFun h t))
      rw [h1, dotProduct_zero] at h2
      exact lt_irrefl _ h2
    have h2 := h.map' _ hinj
    convert h2 using 1
    ext i t
    simp [gramChain, toLpLin_apply, mulVec_mulVec]

/-- The step above, repeated over all layers. -/
theorem exists_gramChain_factors {L : ℕ} {K : Fin L → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {A : Matrix ι (Fin d) ℝ} {y : Fin d → EuclideanSpace ℝ (Fin d)}
    (hy : Orthonormal ℝ fun i => Matrix.toEuclideanLin A (y i)) :
    ∃ p q : Fin L → Fin d → EuclideanSpace ℝ ι, (∀ j, Orthonormal ℝ (p j)) ∧
      (∀ j, Orthonormal ℝ (q j)) ∧
      (∀ j i, 0 < ⟪q j i, Matrix.toEuclideanLin (K j) (p j i)⟫_ℝ) ∧
      ∀ i, ‖gramSchmidt ℝ (fun i => Matrix.toEuclideanLin (gramChain A L K) (y i)) i‖ =
        ∏ j, ⟪q j i, Matrix.toEuclideanLin (K j) (p j i)⟫_ℝ := by
  induction L with
  | zero =>
    refine ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun i => ?_⟩
    rw [Fin.prod_univ_zero]
    simp only [gramChain]
    rw [gramSchmidt_of_orthogonal ℝ fun a b hab => hy.2 hab]
    exact hy.1 i
  | succ L ih =>
    obtain ⟨p, q, hp, hq, hpos, hprod⟩ := ih (fun j => hK j.castSucc)
    set f : Fin d → EuclideanSpace ℝ ι := fun i =>
      Matrix.toEuclideanLin (gramChain A L fun j => K j.castSucc) (y i) with hf
    set A' := Matrix.toEuclideanLin (K (Fin.last L)) with hA'
    have hcomp : (fun i => Matrix.toEuclideanLin (gramChain A (L + 1) K) (y i)) = A' ∘ f := by
      ext i t
      simp [gramChain, toLpLin_apply, mulVec_mulVec, hf, hA']
    have hfi : LinearIndependent ℝ f :=
      linearIndependent_gramChain (fun j => hK j.castSucc) hy.linearIndependent
    have hAfi : LinearIndependent ℝ (A' ∘ f) := by
      rw [← hcomp]
      exact linearIndependent_gramChain hK hy.linearIndependent
    have hstep := norm_gramSchmidt_map A' hfi hAfi
    refine ⟨Fin.snoc p (gramSchmidtNormed ℝ f), Fin.snoc q (gramSchmidtNormed ℝ (A' ∘ f)),
      fun j => ?_, fun j => ?_, fun j => ?_, fun i => ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]; exact gramSchmidtNormed_orthonormal hfi
      · rw [Fin.snoc_castSucc]; exact hp j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]; exact gramSchmidtNormed_orthonormal hAfi
      · rw [Fin.snoc_castSucc]; exact hq j
    · refine Fin.lastCases (fun i => ?_) (fun j => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_last]
        have h1 : 0 < ‖gramSchmidt ℝ (A' ∘ f) i‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero i hAfi)
        rw [hstep i] at h1
        exact pos_of_mul_pos_right h1 (norm_nonneg _)
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hpos j
    · rw [hcomp, hstep i, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← hprod i]

/-- Moves a matrix across the inner product. -/
theorem inner_toEuclideanLin {ι' : Type} [Fintype ι'] [DecidableEq ι'] (A : Matrix ι ι' ℝ)
    (x : EuclideanSpace ℝ ι') (z : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanLin A x, z⟫_ℝ = ⟪x, Matrix.toEuclideanLin A.transpose z⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, star_trivial]
  rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]

/-- The squared error of Section 4, read in any orthonormal basis of the source space. -/
theorem frobSq_eq_sum_basis (X : Matrix (Fin d) (Fin d) ℝ)
    (y : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    frobSq X = ∑ i, ‖Matrix.toEuclideanLin X (y i)‖ ^ 2 := by
  have h : ∀ s, ∑ t, X s t ^ 2 = ∑ i, (Matrix.toEuclideanLin X (y i)) s ^ 2 := fun s => by
    have h1 := y.sum_sq_inner_left (WithLp.toLp 2 (X s))
    rw [EuclideanSpace.real_norm_sq_eq] at h1
    simp only at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, mulVec, dotProduct_comm]
  unfold frobSq
  simp only [h, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

/-- The singular values of the averaged map in Section 6, which are the numbers `t i` in the proof.
Each one is bounded by a product of diagonal entries, not only the products of the largest ones. -/
theorem exists_singular_bound {L : ℕ} {K : Fin L → Matrix ι ι ℝ} (hK : ∀ j, (K j).PosDef)
    {A : Matrix ι (Fin d) ℝ} (hA : A.transpose * A = 1) :
    ∃ (p q : Fin L → Fin d → EuclideanSpace ℝ ι) (t : Fin d → ℝ), (∀ j, Orthonormal ℝ (p j)) ∧
      (∀ j, Orthonormal ℝ (q j)) ∧
      (∀ j i, 0 < ⟪q j i, Matrix.toEuclideanLin (K j) (p j i)⟫_ℝ) ∧
      (∀ i, 0 ≤ t i ∧ t i ≤ ∏ j, ⟪q j i, Matrix.toEuclideanLin (K j) (p j i)⟫_ℝ) ∧
      ∑ i, (1 - t i) ^ 2 ≤ frobSq (1 - A.transpose * gramChain A L K) := by
  set M := A.transpose * gramChain A L K with hM
  have hsym : (M.transpose * M).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  set y := hsym.eigenvectorBasis with hy
  have hiso : ∀ x z : EuclideanSpace ℝ (Fin d),
      ⟪Matrix.toEuclideanLin A x, Matrix.toEuclideanLin A z⟫_ℝ = ⟪x, z⟫_ℝ := fun x z => by
    rw [inner_toEuclideanLin]
    congr 1
    ext s
    simp [toLpLin_apply, mulVec_mulVec, hA]
  have hAy : Orthonormal ℝ fun i => Matrix.toEuclideanLin A (y i) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h := hiso (y i) (y i)
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, y.orthonormal.1 i, one_pow] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · exact (hiso _ _).trans (y.orthonormal.2 hij)
  have hMy : ∀ i j, i ≠ j →
      ⟪Matrix.toEuclideanLin M (y i), Matrix.toEuclideanLin M (y j)⟫_ℝ = 0 := fun i j hij => by
    rw [inner_toEuclideanLin]
    have h : Matrix.toEuclideanLin M.transpose (Matrix.toEuclideanLin M (y j)) =
        hsym.eigenvalues j • y j := by
      have h1 := hsym.mulVec_eigenvectorBasis j
      ext s
      have h2 := congrFun h1 s
      simpa [toLpLin_apply, mulVec_mulVec] using h2
    rw [h, real_inner_smul_right, y.orthonormal.2 hij, mul_zero]
  obtain ⟨p, q, hp, hq, hpos, hprod⟩ := exists_gramChain_factors hK hAy
  set x : Fin d → EuclideanSpace ℝ ι := fun i =>
    Matrix.toEuclideanLin (gramChain A L K) (y i) with hx
  have hMx : ∀ i, Matrix.toEuclideanLin M (y i) = Matrix.toEuclideanLin A.transpose (x i) :=
    fun i => by
      ext s
      simp [toLpLin_apply, mulVec_mulVec, hM, hx]
  refine ⟨p, q, fun i => ‖Matrix.toEuclideanLin M (y i)‖, hp, hq, hpos,
    fun i => ⟨norm_nonneg _, ?_⟩, ?_⟩
  · rw [← hprod i]
    change ‖Matrix.toEuclideanLin M (y i)‖ ≤ _
    set u := Matrix.toEuclideanLin M (y i) with hu
    rcases eq_or_ne ‖u‖ 0 with h0 | h0
    · rw [h0]; exact norm_nonneg _
    have hort : ∀ w ∈ Submodule.span ℝ (x '' Set.Iio i),
        ⟪Matrix.toEuclideanLin A u, w⟫_ℝ = 0 := fun w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, hj, rfl⟩ := hw
        rw [inner_toEuclideanLin, ← hMx j]
        exact hMy i j (ne_of_gt hj)
      | zero => exact inner_zero_right _
      | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
      | smul a b _ hb => rw [real_inner_smul_right, hb, mul_zero]
    have h1 := hort _ (sub_gramSchmidt_mem x i)
    rw [inner_sub_right, inner_toEuclideanLin A u (x i), ← hMx i,
      real_inner_self_eq_norm_sq] at h1
    have h2 := real_inner_le_norm (Matrix.toEuclideanLin A u) (gramSchmidt ℝ x i)
    have h3 : ‖Matrix.toEuclideanLin A u‖ = ‖u‖ := by
      have h := hiso u u
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
    rw [h3] at h2
    have h4 : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    refine le_of_mul_le_mul_left ?_ h4
    have h5 : ‖u‖ ^ 2 - ⟪Matrix.toEuclideanLin A u, gramSchmidt ℝ x i⟫_ℝ = 0 := h1
    nlinarith
  · rw [frobSq_eq_sum_basis _ y]
    refine Finset.sum_le_sum fun i _ => ?_
    have h : Matrix.toEuclideanLin (1 - M) (y i) = y i - Matrix.toEuclideanLin M (y i) := by
      ext s
      simp [toLpLin_apply]
    have h1 := abs_norm_sub_norm_le (y i) (Matrix.toEuclideanLin M (y i))
    rw [y.orthonormal.1 i] at h1
    rw [h, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2

end Chain

end SharpLossBarrierAveragingAnyFixedNumberJointly
