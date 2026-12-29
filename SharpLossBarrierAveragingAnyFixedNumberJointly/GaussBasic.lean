/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Kernel
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Independent standard normals

Linear images of independent standard normals, the regrouping of coordinates into blocks, and the
second moments used in Sections 1 and 3 of the written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

/-- The law of independent standard normals indexed by `ι`. -/
def stdNormal (ι : Type) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (ι : Type) [Fintype ι] : IsProbabilityMeasure (stdNormal ι) := by
  unfold stdNormal; infer_instance

/-- The law `γ` of a block of independent standard normals is a probability measure. -/
instance isProbabilityMeasure_normalLaw (d : ℕ) : IsProbabilityMeasure (normalLaw d) := by
  unfold normalLaw; infer_instance

/-- The projection to the sphere is measurable, so that the law of a row is defined. -/
@[fun_prop]
theorem measurable_toSphere {d : ℕ} : Measurable (toSphere (d := d)) := by
  unfold toSphere; fun_prop

/-- The law `σ` of a scaled row is a probability measure. -/
instance isProbabilityMeasure_sphereLaw (d : ℕ) : IsProbabilityMeasure (sphereLaw d) := by
  unfold sphereLaw; infer_instance

/-- The characteristic function of a linear image. It identifies every Gaussian law below by its
covariance alone. -/
theorem charFunDual_map_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix κ ι ℝ) (L : StrongDual ℝ (κ → ℝ)) :
    charFunDual (Measure.map A.mulVec (stdNormal ι)) L =
      Complex.exp (-((∑ i, ∑ j, L (Pi.single i 1) * (A * A.transpose) i j *
        L (Pi.single j 1) : ℝ) : ℂ) / 2) := by
  have hL : ∀ x, L (A.mulVec x) = ∑ j, (∑ i, L (Pi.single i 1) * A i j) * x j := by
    intro x
    have h1 : A.mulVec x = ∑ i, (A.mulVec x i) • (Pi.single i 1 : κ → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum]
    simp_rw [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hm : Measurable (A.mulVec : (ι → ℝ) → κ → ℝ) := by
    unfold Matrix.mulVec dotProduct; fun_prop
  rw [charFunDual_apply, integral_map hm.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [hL]
  have h2 : ∀ x : ι → ℝ,
      Complex.exp (((∑ j, (∑ i, L (Pi.single i 1) * A i j) * x j : ℝ) : ℂ) * Complex.I) =
      ∏ j, Complex.exp (((∑ i, L (Pi.single i 1) * A i j : ℝ) : ℂ) * (x j : ℂ) * Complex.I) := by
    intro x
    rw [← Complex.exp_sum]
    push_cast
    rw [Finset.sum_mul]
  simp_rw [h2]
  rw [stdNormal, integral_fintype_prod_eq_prod
    (f := fun j (y : ℝ) =>
      Complex.exp (((∑ i, L (Pi.single i 1) * A i j : ℝ) : ℂ) * (y : ℂ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  have h3 : (∑ i, ∑ j, L (Pi.single i 1) * (A * A.transpose) i j * L (Pi.single j 1) : ℝ) =
      ∑ j, (∑ i, L (Pi.single i 1) * A i j) ^ 2 := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul_sum, Finset.mul_sum,
      Finset.sum_mul]
    have h4 : ∀ i : κ, (∑ x : κ, ∑ i_1 : ι,
        L (Pi.single i 1) * (A i i_1 * A x i_1) * L (Pi.single x 1)) =
        ∑ i_1 : ι, ∑ x : κ, L (Pi.single i 1) * (A i i_1 * A x i_1) * L (Pi.single x 1) :=
      fun i => Finset.sum_comm
    simp_rw [h4]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [h3]
  push_cast
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp

/-- A linear image of independent standard normals depends only on its covariance. This gives the
rotation invariance and the laws of the marginals used in Section 1. -/
theorem map_mulVec_congr {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
    (A : Matrix κ ι ℝ) (B : Matrix κ ι' ℝ) (h : A * A.transpose = B * B.transpose) :
    Measure.map A.mulVec (stdNormal ι) = Measure.map B.mulVec (stdNormal ι') := by
  classical
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map_mulVec, charFunDual_map_mulVec, h]

/-- Regrouping the coordinates into blocks, needed because the written proof uses the flat vector
and its blocks interchangeably. -/
theorem map_curry_stdNormal (κ : Type) [Fintype κ] (d : ℕ) :
    Measure.map (fun (x : κ × Fin d → ℝ) i s => x (i, s)) (stdNormal (κ × Fin d)) =
      Measure.pi fun _ : κ => normalLaw d := by
  classical
  have hm : Measurable fun (z : κ → Fin d → ℝ) (u : κ × Fin d) => z u.1 u.2 := by fun_prop
  have hm' : Measurable fun (x : κ × Fin d → ℝ) (i : κ) (s : Fin d) => x (i, s) := by fun_prop
  have h1 : stdNormal (κ × Fin d) =
      Measure.map (fun (z : κ → Fin d → ℝ) (u : κ × Fin d) => z u.1 u.2)
        (Measure.pi fun _ : κ => normalLaw d) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have : (fun (z : κ → Fin d → ℝ) (u : κ × Fin d) => z u.1 u.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun t => s (i, t) := by
      ext z; simp
    rw [this, Measure.pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [normalLaw, Measure.pi_pi]
  rw [h1, Measure.map_map hm' hm]
  exact Measure.map_id

/-! ## Moments -/

/-- One coordinate has moments of every order. -/
theorem memLp_coord {ι : Type} [Fintype ι] (j : ι) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (fun x : ι → ℝ => x j) p (stdNormal ι) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j)

/-- Linear functionals of normals have second moments, which makes the expectations in Section 3
finite. -/
theorem memLp_linear {ι : Type} [Fintype ι] (u : ι → ℝ) :
    MemLp (fun x : ι → ℝ => ∑ j, u j * x j) 2 (stdNormal ι) :=
  memLp_finsetSum _ fun j _ => (memLp_coord j 2 (by simp)).const_mul (u j)

/-- The coordinates are uncorrelated with variance one. -/
theorem integral_coord_mul {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∫ x, x i * x j ∂stdNormal ι = if i = j then 1 else 0 := by
  have h0 : ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have h2 : ∫ y : ℝ, y * y ∂gaussianReal 0 1 = 1 := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero (by fun_prop) h0] at this
    simpa [sq] using this
  split_ifs with h
  · subst h
    rw [← h2]
    exact integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun y : ℝ => y * y) (by fun_prop)
  · have hp : ∀ x : ι → ℝ, x i * x j =
        ∏ l, (if l = i ∨ l = j then x l else 1) := by
      intro x
      rw [← Finset.prod_filter, show (Finset.univ.filter fun l => l = i ∨ l = j) = {i, j} by
        ext l; simp, Finset.prod_pair h]
    simp_rw [hp]
    rw [stdNormal, integral_fintype_prod_eq_prod
      (f := fun l (y : ℝ) => if l = i ∨ l = j then y else 1)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The covariance of two linear functionals, used for the second moment matrix in Section 3. -/
theorem integral_linear_mul {ι : Type} [Fintype ι] (u v : ι → ℝ) :
    ∫ x, (∑ j, u j * x j) * (∑ j, v j * x j) ∂stdNormal ι = ∑ j, u j * v j := by
  classical
  simp_rw [Finset.sum_mul_sum]
  have hi : ∀ i j : ι, Integrable (fun x : ι → ℝ => u i * x i * (v j * x j)) (stdNormal ι) := by
    intro i j
    exact ((memLp_coord i 2 (by simp)).const_mul (u i)).integrable_mul
      ((memLp_coord j 2 (by simp)).const_mul (v j))
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  have : ∀ j, ∫ x : ι → ℝ, u i * x i * (v j * x j) ∂stdNormal ι =
      u i * v j * if i = j then 1 else 0 := by
    intro j
    rw [← integral_coord_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  simp [this]

end SharpLossBarrierAveragingAnyFixedNumberJointly
