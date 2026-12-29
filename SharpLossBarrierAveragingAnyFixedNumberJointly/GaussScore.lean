/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Order.Star.Real

/-!
# The exponential of the Gaussian score as a density

`exp ℓ_T` is the density of the normal law with covariance `T` relative to independent standard
normals. Its marginals on blocks have the same form. Section 1 of the written proof starts from
these facts.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory Matrix

/-! ## Flat coordinates -/

/-- The score with the coordinates in one index set `ι`: the log likelihood of the normal law with
covariance `T` relative to independent standard normals. -/
def flatScore {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  -Real.log T.det / 2 + (∑ u, ∑ v, x u * (1 - T⁻¹) u v * x v) / 2

/-- The double sum in the score is a quadratic form, so that matrix identities apply to it. -/
theorem sum_mul_mul_eq_dotProduct {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    ∑ u, ∑ v, x u * M u v * y v = x ⬝ᵥ M *ᵥ y := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- The square length of a linear image, used to change variables in the Gaussian exponent. -/
theorem mulVec_dotProduct_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℝ)
    (x y : ι → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A.transpose * A) *ᵥ y := by
  rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

/-- The score is measurable, so its exponential is measurable. For positive definite `T` that
exponential is the relative density. -/
@[fun_prop]
theorem measurable_flatScore {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    Measurable (flatScore T) := by
  unfold flatScore; fun_prop

/-- The Lebesgue density of independent standard normals. The change of variables in Section 1 is
carried out for Lebesgue measure. -/
theorem stdNormal_eq_withDensity (ι : Type) [Fintype ι] :
    stdNormal ι = volume.withDensity fun x =>
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(x ⬝ᵥ x) / 2)) := by
  have hf : ∀ x : ι → ℝ, (√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(x ⬝ᵥ x) / 2) =
      ∏ i, gaussianPDFReal 0 1 (x i) := by
    intro x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    simp [dotProduct, sq]
  simp_rw [hf]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_eq_prod (f := fun _ y => gaussianPDFReal 0 1 y),
      ENNReal.ofReal_prod_of_nonneg fun i _ =>
        integral_nonneg fun y => gaussianPDFReal_nonneg 0 1 y]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  · exact Integrable.fintype_prod fun i => (integrable_gaussianPDFReal 0 1).integrableOn
  · exact .of_forall fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 _

/-- The symmetric square root of the covariance, through which every normal law is a linear image
of independent standard normals. -/
theorem exists_symm_sqrt {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : T.PosDef) :
    ∃ A : Matrix ι ι ℝ, A.transpose = A ∧ A * A = T ∧ 0 < A.det := by
  open scoped MatrixOrder in
  have h0 : (0 : Matrix ι ι ℝ) ≤ T := hT.posSemidef.nonneg
  have h1 := CFC.sqrt_mul_sqrt_self T h0
  have h2 := (CFC.sqrt_nonneg T).posSemidef
  have h3 : (CFC.sqrt T).transpose = CFC.sqrt T := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h2.isHermitian.eq
  refine ⟨CFC.sqrt T, h3, h1, lt_of_le_of_ne h2.det_nonneg fun h => ?_⟩
  have := hT.det_pos
  rw [← h1, det_mul, ← h] at this
  simp at this

/-- The change of measure `E₀[exp ℓ_T · F] = E_T[F]` of Section 1, for a symmetric square root. -/
theorem withDensity_flatScore_sqrt {ι : Type} [Fintype ι] [DecidableEq ι] {T A : Matrix ι ι ℝ}
    (hA : A.transpose = A) (hAT : A * A = T) (hd : 0 < A.det) :
    (stdNormal ι).withDensity (fun x => ENNReal.ofReal (Real.exp (flatScore T x))) =
      Measure.map A.mulVec (stdNormal ι) := by
  have hm : Measurable (A.mulVec : (ι → ℝ) → ι → ℝ) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  have hm' : Measurable (A⁻¹.mulVec : (ι → ℝ) → ι → ℝ) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  have hu : IsUnit A.det := hd.ne'.isUnit
  set ρ : (ι → ℝ) → ℝ := fun x =>
    (√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(x ⬝ᵥ x) / 2) with hρ
  have hρm : Measurable ρ := by
    simp only [hρ, dotProduct]; fun_prop
  have hγ : stdNormal ι = volume.withDensity fun x => ENNReal.ofReal (ρ x) :=
    stdNormal_eq_withDensity ι
  have hkey : ∀ y, |(A.det)⁻¹| * ρ (A⁻¹ *ᵥ y) = ρ y * Real.exp (flatScore T y) := by
    intro y
    have h1 : (A⁻¹ *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ y) = y ⬝ᵥ T⁻¹ *ᵥ y := by
      rw [mulVec_dotProduct_mulVec, transpose_nonsing_inv, hA, ← Matrix.mul_inv_rev, hAT]
    have h2 : Real.exp (-Real.log T.det / 2) = (A.det)⁻¹ := by
      rw [← hAT, det_mul, Real.log_mul hd.ne' hd.ne',
        show -(Real.log A.det + Real.log A.det) / 2 = -Real.log A.det by ring, Real.exp_neg,
        Real.exp_log hd]
    simp only [hρ, flatScore]
    rw [h1, sum_mul_mul_eq_dotProduct, sub_mulVec, dotProduct_sub, one_mulVec, Real.exp_add, h2,
      abs_of_pos (inv_pos.2 hd),
      show -(y ⬝ᵥ T⁻¹ *ᵥ y) / 2 = -(y ⬝ᵥ y) / 2 + (y ⬝ᵥ y - y ⬝ᵥ T⁻¹ *ᵥ y) / 2 by ring,
      Real.exp_add]
    ring
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_map hF hm, hγ,
    lintegral_withDensity_eq_lintegral_mul _ hρm.ennreal_ofReal (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hρm.ennreal_ofReal
      (show Measurable fun x => F (A.mulVec x) from hF.comp hm)]
  have hG : Measurable fun y => ENNReal.ofReal (ρ (A⁻¹ *ᵥ y)) * F y := by fun_prop
  have hvol := Real.map_matrix_volume_pi_eq_smul_volume_pi hd.ne'
  have h3 : ∫⁻ x, ENNReal.ofReal (ρ x) * F (A *ᵥ x) =
      ∫⁻ y, ENNReal.ofReal (ρ (A⁻¹ *ᵥ y)) * F y ∂(Measure.map (toLin' A) volume) := by
    rw [show ⇑(toLin' A) = A.mulVec from rfl, lintegral_map hG hm]
    refine lintegral_congr fun x => ?_
    rw [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec]
  simp only [Pi.mul_apply]
  rw [h3, hvol, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hG]
  refine lintegral_congr fun y => ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by simp only [hρ]; positivity),
    ← ENNReal.ofReal_mul (abs_nonneg _), hkey]

/-- The Gaussian integral of an exponential quadratic form, read off from the total mass of the
normal law. It gives the exponential moments of the score in Section 3. -/
theorem lintegral_exp_quadratic {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((x ⬝ᵥ (1 - M) *ᵥ x) / 2)) ∂stdNormal ι =
      ENNReal.ofReal (Real.exp (-Real.log M.det / 2)) := by
  obtain ⟨A, h1, h2, h3⟩ := exists_symm_sqrt hM.inv
  have hm : Measurable (A.mulVec : (ι → ℝ) → ι → ℝ) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  have h := congrArg (fun μ => μ Set.univ) (withDensity_flatScore_sqrt h1 h2 h3)
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ] at h
  have h4 : ∀ x, ENNReal.ofReal (Real.exp (flatScore M⁻¹ x)) =
      ENNReal.ofReal (Real.exp (Real.log M.det / 2)) *
        ENNReal.ofReal (Real.exp ((x ⬝ᵥ (1 - M) *ᵥ x) / 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, flatScore,
      sum_mul_mul_eq_dotProduct, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv, neg_neg,
      nonsing_inv_nonsing_inv _ hM.det_pos.ne'.isUnit]
  simp_rw [h4] at h
  rw [lintegral_const_mul _ (by simp only [dotProduct, mulVec]; fun_prop)] at h
  have h5 : ENNReal.ofReal (Real.exp (-Real.log M.det / 2)) *
      ENNReal.ofReal (Real.exp (Real.log M.det / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp [neg_div]
  calc _ = ENNReal.ofReal (Real.exp (-Real.log M.det / 2)) *
        ENNReal.ofReal (Real.exp (Real.log M.det / 2)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp ((x ⬝ᵥ (1 - M) *ᵥ x) / 2)) ∂stdNormal ι := by
          rw [h5, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

/-! ## Blocks -/

/-- The score in block coordinates is the flat score. -/
theorem score_curry {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (x : κ × Fin d → ℝ) :
    score T (fun i s => x (i, s)) = flatScore T x := rfl

/-- The score is a measurable function of the blocks. -/
@[fun_prop]
theorem measurable_score {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) : Measurable (score T) := by
  unfold score; fun_prop

/-- The law with density `exp ℓ_T` relative to independent standard normal blocks. For positive
definite `T` it is the normal law with covariance `T`, written `E_T` in these files. -/
def tiltLaw {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) : Measure (κ → Fin d → ℝ) :=
  (Measure.pi fun _ : κ => normalLaw d).withDensity fun z =>
    ENNReal.ofReal (Real.exp (score T z))

/-- The change of measure of Section 1 in block form: any factor `B Bᵀ = T` may be used. -/
theorem tiltLaw_eq_map {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (B : Matrix (κ × Fin d) ι ℝ)
    (hB : B * B.transpose = T) :
    tiltLaw T = Measure.map (fun x i s => (B *ᵥ x) (i, s)) (stdNormal ι) := by
  obtain ⟨A, h1, h2, h3⟩ := exists_symm_sqrt hT
  have hc : Measurable fun (x : κ × Fin d → ℝ) (i : κ) (s : Fin d) => x (i, s) := by fun_prop
  have hB' : Measurable (B.mulVec : (ι → ℝ) → κ × Fin d → ℝ) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  have h4 : Measure.map (fun x i s => (B *ᵥ x) (i, s)) (stdNormal ι) =
      Measure.map (fun (x : κ × Fin d → ℝ) (i : κ) (s : Fin d) => x (i, s))
        (Measure.map B.mulVec (stdNormal ι)) := by
    rw [Measure.map_map hc hB']; rfl
  rw [h4, map_mulVec_congr B A (by rw [hB, h1, h2]), ← withDensity_flatScore_sqrt h1 h2 h3,
    tiltLaw, ← map_curry_stdNormal]
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_map (by fun_prop) hc,
    lintegral_map hF hc, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (show Measurable fun x : κ × Fin d → ℝ => F (fun i s => x (i, s)) from hF.comp hc)]
  rfl

/-- `E₀ exp ℓ_T = 1`. -/
theorem isProbabilityMeasure_tiltLaw {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) :
    IsProbabilityMeasure (tiltLaw T) := by
  obtain ⟨A, h1, h2, -⟩ := exists_symm_sqrt hT
  rw [tiltLaw_eq_map hT A (by rw [h1, h2])]
  infer_instance

/-- Principal submatrices of a positive definite matrix are positive definite, so the marginals
again have a score. -/
theorem posDef_subGram {κ : Type} {d : ℕ} {T : Matrix (κ × Fin d) (κ × Fin d) ℝ}
    (hT : T.PosDef) (A : Finset κ) : (subGram A T).PosDef := by
  refine hT.submatrix fun x y h => ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

/-- The marginal of `E_T` on the blocks in `A` is `E_{T_A}`, used in (7) of the written proof. -/
theorem map_restrict_tiltLaw {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (A : Finset κ) :
    Measure.map (fun (z : κ → Fin d → ℝ) (i : {i // i ∈ A}) => z i) (tiltLaw T) =
      tiltLaw (subGram A T) := by
  obtain ⟨R, h1, h2, -⟩ := exists_symm_sqrt hT
  have hR : Measurable fun (x : κ × Fin d → ℝ) i s => (R *ᵥ x) (i, s) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  rw [tiltLaw_eq_map hT R (by rw [h1, h2]), Measure.map_map (by fun_prop) hR,
    tiltLaw_eq_map (posDef_subGram hT A)
      (R.submatrix (fun x : {i // i ∈ A} × Fin d => ((x.1 : κ), x.2)) id) (by
        rw [transpose_submatrix, h1]
        ext x y
        simp [subGram, ← h2, mul_apply])]
  rfl

/-- Each block of `E_T` is a standard normal vector when `T` has identity blocks. -/
theorem map_block_tiltLaw {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T) (i : κ) :
    Measure.map (fun z : κ → Fin d → ℝ => z i) (tiltLaw T) = normalLaw d := by
  obtain ⟨R, h1, h2, -⟩ := exists_symm_sqrt hT
  have hR : Measurable fun (x : κ × Fin d → ℝ) i s => (R *ᵥ x) (i, s) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  rw [tiltLaw_eq_map hT R (by rw [h1, h2]), Measure.map_map (by fun_prop) hR]
  have h := map_mulVec_congr (R.submatrix (fun s : Fin d => (i, s)) id)
    (1 : Matrix (Fin d) (Fin d) ℝ) (by
      rw [transpose_submatrix, h1, transpose_one, Matrix.mul_one]
      ext s t
      simpa [← h2, mul_apply] using hu i s t)
  have h3 : (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ)) = id := by ext x; simp
  rw [h3, Measure.map_id] at h
  exact h

/-- The covariance of `E_T` is `T`. This is the main term of the second moment matrix in
Section 3. -/
theorem integral_tiltLaw_mul {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (i l : κ) (x y : Fin d → ℝ) :
    ∫ z, (∑ s, x s * z i s) * (∑ t, y t * z l t) ∂tiltLaw T =
      ∑ s, ∑ t, x s * T (i, s) (l, t) * y t := by
  obtain ⟨R, h1, h2, -⟩ := exists_symm_sqrt hT
  have hR : Measurable fun (x : κ × Fin d → ℝ) i s => (R *ᵥ x) (i, s) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  rw [tiltLaw_eq_map hT R (by rw [h1, h2]), integral_map hR.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have h3 : ∀ (w : Fin d → ℝ) (i : κ) (v : κ × Fin d → ℝ),
      ∑ s, w s * (R *ᵥ v) (i, s) = ∑ j, (∑ s, w s * R (i, s) j) * v j := by
    intro w i v
    simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  simp_rw [h3]
  rw [integral_linear_mul]
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← h2, mul_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : R j (l, t) = R (l, t) j := congrFun₂ h1 (l, t) j
  rw [this]; ring

end SharpLossBarrierAveragingAnyFixedNumberJointly
