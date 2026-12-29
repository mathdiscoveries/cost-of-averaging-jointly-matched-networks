/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussBasic

/-!
# The law of a row of a Haar orthogonal matrix

A standard normal vector is a radius times an independent uniform direction, and the direction has
the law of a row of a Haar orthogonal matrix. Section 1 of the written proof uses both facts.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

/-- The Haar law has total mass one, needed to average the rotation invariance over it. -/
theorem haar_total_mass (d : ℕ) : IsProbabilityMeasure (haarOrthogonal d) :=
  ⟨Measure.haarMeasure_self⟩

/-- Left invariance: every unit vector gives the same row law. -/
theorem lintegral_haar_mul_left {d : ℕ} (V : Matrix.orthogonalGroup (Fin d) ℝ)
    (F : Matrix.orthogonalGroup (Fin d) ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ U, F (V * U) ∂haarOrthogonal d = ∫⁻ U, F U ∂haarOrthogonal d := by
  have h : Measure.map (fun U => V * U) (haarOrthogonal d) = haarOrthogonal d :=
    (Measure.isMulLeftInvariant_haarMeasure _).map_mul_left_eq_self V
  conv_rhs => rw [← h]
  rw [lintegral_map hF (continuous_const_mul V).measurable]

/-- The entries of an orthogonal matrix are measurable, so that the row law is defined. -/
theorem measurable_haar_entry {d : ℕ} (r s : Fin d) :
    Measurable fun U : Matrix.orthogonalGroup (Fin d) ℝ => (U : Matrix (Fin d) (Fin d) ℝ) r s :=
  ((Continuous.matrix_elem continuous_id r s).measurable).comp measurable_subtype_coe

/-- A unit vector is a row of some orthogonal matrix. With left invariance this shows that the row
law does not depend on the unit vector. -/
theorem exists_orthogonal_row {d : ℕ} (r : Fin d) (x : Fin d → ℝ) (hx : ∑ t, x t ^ 2 = 1) :
    ∃ V : Matrix.orthogonalGroup (Fin d) ℝ, ∀ s, (V : Matrix (Fin d) (Fin d) ℝ) r s = x s := by
  classical
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun _ => WithLp.toLp 2 x
  have hn : ‖WithLp.toLp 2 x‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [hx]
  have hv : Orthonormal ℝ (({r} : Set (Fin d)).domRestrict v) := by
    refine ⟨fun i => hn, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨Matrix.of fun i s => b i s, ?_⟩, fun s => ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have := b.inner_eq_ite j i
    rw [PiLp.inner_apply] at this
    simp only [RCLike.inner_apply, conj_trivial] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [eq_comm (a := i)]
    exact this
  · have := hb r rfl
    simp [this, v]

/-- Rotation invariance of independent standard normals. -/
theorem map_vecMul_normalLaw {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    Measure.map (fun g => Matrix.vecMul g (U : Matrix (Fin d) (Fin d) ℝ)) (normalLaw d) =
      normalLaw d := by
  have h := map_mulVec_congr (U : Matrix (Fin d) (Fin d) ℝ).transpose
    (1 : Matrix (Fin d) (Fin d) ℝ) (by
      have := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 U.2
      simpa [Matrix.star_eq_conjTranspose] using this)
  have h1 : (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ)) = id := by
    ext x; simp
  rw [h1, Measure.map_id] at h
  have h2 : (fun g : Fin d → ℝ => Matrix.vecMul g (U : Matrix (Fin d) (Fin d) ℝ)) =
      (U : Matrix (Fin d) (Fin d) ℝ).transpose.mulVec := by
    ext g; simp [Matrix.mulVec_transpose]
  rw [h2]
  exact h

/-- A normal vector is almost surely nonzero, so its direction is defined. -/
theorem ae_sq_pos {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ g ∂normalLaw d, 0 < ∑ t, g t ^ 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  filter_upwards [Measure.ae_eval_ne (μ := fun _ : Fin d => gaussianReal 0 1) ⟨0, hd⟩ 0] with g hg
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, hd⟩, Finset.mem_univ _, by positivity⟩

/-- Independence of radius and direction, in the form with a Haar row as the direction. Averaging
rotation invariance over the Haar law proves it. -/
theorem lintegral_normalLaw_eq_haar {d : ℕ} (r : Fin d) (F : (Fin d → ℝ) → ENNReal)
    (hF : Measurable F) :
    ∫⁻ g, F g ∂normalLaw d = ∫⁻ g, ∫⁻ U, F (fun s => Real.sqrt (∑ t, g t ^ 2) *
      (U : Matrix (Fin d) (Fin d) ℝ) r s) ∂haarOrthogonal d ∂normalLaw d := by
  have := haar_total_mass d
  have hm : ∀ s, Measurable fun p : (Fin d → ℝ) × Matrix.orthogonalGroup (Fin d) ℝ =>
      ∑ t, p.1 t * (p.2 : Matrix (Fin d) (Fin d) ℝ) t s := fun s =>
    Finset.measurable_sum _ fun t _ => ((measurable_pi_apply t).comp measurable_fst).mul
      ((measurable_haar_entry t s).comp measurable_snd)
  have hvm : ∀ U : Matrix.orthogonalGroup (Fin d) ℝ, Measurable fun g : Fin d → ℝ =>
      Matrix.vecMul g (U : Matrix (Fin d) (Fin d) ℝ) := by
    intro U; unfold Matrix.vecMul dotProduct; fun_prop
  have h1 : ∀ U : Matrix.orthogonalGroup (Fin d) ℝ,
      ∫⁻ g, F (Matrix.vecMul g (U : Matrix (Fin d) (Fin d) ℝ)) ∂normalLaw d =
        ∫⁻ g, F g ∂normalLaw d := by
    intro U
    conv_rhs => rw [← map_vecMul_normalLaw U]
    rw [lintegral_map hF (hvm U)]
  have h2 : ∫⁻ g, F g ∂normalLaw d = ∫⁻ U, ∫⁻ g,
      F (Matrix.vecMul g (U : Matrix (Fin d) (Fin d) ℝ)) ∂normalLaw d ∂haarOrthogonal d := by
    simp_rw [h1]; simp
  rw [h2, lintegral_lintegral_swap]
  · refine lintegral_congr fun g => ?_
    obtain ⟨V, hV⟩ : ∃ V : Matrix.orthogonalGroup (Fin d) ℝ, ∀ s,
        g s = Real.sqrt (∑ t, g t ^ 2) * (V : Matrix (Fin d) (Fin d) ℝ) r s := by
      by_cases h0 : ∑ t, g t ^ 2 = 0
      · refine ⟨1, fun s => ?_⟩
        have := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (g t)).1 h0 s
          (Finset.mem_univ s)
        rw [h0]; simpa using this
      · have hp : 0 < ∑ t, g t ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
        have hs := Real.sqrt_pos.2 hp
        obtain ⟨V, hV⟩ := exists_orthogonal_row r (fun s => g s / Real.sqrt (∑ t, g t ^ 2)) (by
          simp_rw [div_pow]
          rw [← Finset.sum_div, Real.sq_sqrt hp.le, div_self h0])
        refine ⟨V, fun s => ?_⟩
        rw [hV]; field_simp
    have hG : Measurable fun U : Matrix.orthogonalGroup (Fin d) ℝ =>
        F (fun s => Real.sqrt (∑ t, g t ^ 2) * (U : Matrix (Fin d) (Fin d) ℝ) r s) :=
      hF.comp (Measurable.of_eval fun s => (measurable_haar_entry r s).const_mul _)
    rw [← lintegral_haar_mul_left V _ hG]
    refine lintegral_congr fun U => ?_
    congr 1
    ext s
    simp only [Matrix.vecMul, dotProduct, Submonoid.coe_mul, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_lhs => rw [hV t]
    ring
  · refine (hF.comp (Measurable.of_eval fun s => ?_)).aemeasurable
    exact (hm s).comp measurable_swap

/-- Scaling a unit vector by a positive radius does not change its projection to the sphere. -/
theorem toSphere_mul_unit {d : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin d → ℝ) (hv : ∑ t, v t ^ 2 = 1) :
    toSphere (fun s => c * v s) = fun s => Real.sqrt d * v s := by
  ext s
  unfold toSphere
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, hv, mul_one, Real.sqrt_sq hc.le]
  field_simp

/-- The rows of an orthogonal matrix are unit vectors. -/
theorem orthogonal_row_sq {d : ℕ} (U : Matrix.orthogonalGroup (Fin d) ℝ) (r : Fin d) :
    ∑ t, (U : Matrix (Fin d) (Fin d) ℝ) r t ^ 2 = 1 := by
  have := congrFun₂ ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 U.2) r r
  simpa [Matrix.mul_apply, sq] using this

/-- The scaled row of a Haar orthogonal matrix has the uniform law `σ` on the sphere, as stated
at the start of Section 1. -/
theorem haar_row_law {d : ℕ} (hd : 1 ≤ d) (r : Fin d) :
    Measure.map (fun (U : Matrix.orthogonalGroup (Fin d) ℝ) s =>
      Real.sqrt d * (U : Matrix (Fin d) (Fin d) ℝ) r s) (haarOrthogonal d) = sphereLaw d := by
  have hm : Measurable fun (U : Matrix.orthogonalGroup (Fin d) ℝ) s =>
      Real.sqrt d * (U : Matrix (Fin d) (Fin d) ℝ) r s :=
    Measurable.of_eval fun s => (measurable_haar_entry r s).const_mul _
  refine (Measure.ext_of_lintegral _ fun F hF => ?_).symm
  rw [sphereLaw, lintegral_map hF measurable_toSphere, lintegral_map hF hm,
    lintegral_normalLaw_eq_haar r (F := fun g => F (toSphere g)) (hF.comp measurable_toSphere)]
  rw [lintegral_congr_ae (g := fun _ => ∫⁻ U, F (fun s => Real.sqrt d *
    (U : Matrix (Fin d) (Fin d) ℝ) r s) ∂haarOrthogonal d)]
  · simp
  · filter_upwards [ae_sq_pos hd] with g hg
    refine lintegral_congr fun U => ?_
    rw [toSphere_mul_unit (Real.sqrt_pos.2 hg) _ (orthogonal_row_sq U r)]

/-- The sphere has radius `√d`. -/
theorem sphere_norm {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ z ∂sphereLaw d, ∑ t, z t ^ 2 = (d : ℝ) := by
  have hs : MeasurableSet {z : Fin d → ℝ | ∑ t, z t ^ 2 = (d : ℝ)} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [sphereLaw, ae_map_iff measurable_toSphere.aemeasurable hs]
  filter_upwards [ae_sq_pos hd] with g hg
  unfold toSphere
  simp_rw [mul_pow, div_pow]
  rw [← Finset.mul_sum, Real.sq_sqrt hg.le, Real.sq_sqrt (Nat.cast_nonneg d)]
  field_simp

/-- The row law is symmetric, which lets a sign be absorbed in a row. -/
theorem sphereLaw_neg (d : ℕ) : Measure.map (fun z => -z) (sphereLaw d) = sphereLaw d := by
  have h := map_mulVec_congr (-1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)
    (by simp [Matrix.transpose_neg])
  have h1 : (Matrix.mulVec (1 : Matrix (Fin d) (Fin d) ℝ)) = id := by ext x; simp
  have h2 : (Matrix.mulVec (-1 : Matrix (Fin d) (Fin d) ℝ)) = fun x => -x := by
    ext x; simp [Matrix.neg_mulVec]
  rw [h1, h2, Measure.map_id] at h
  have h3 : (fun z => -z) ∘ toSphere (d := d) = toSphere ∘ fun z => -z := by
    ext g s; simp [toSphere]
  rw [sphereLaw, Measure.map_map measurable_neg measurable_toSphere, h3,
    ← Measure.map_map measurable_toSphere measurable_neg]
  congr 1

/-! ## Radius and direction of every block -/

/-- The scaled radius `R = |g| / √d` of Section 1. -/
def radius {d : ℕ} (g : Fin d → ℝ) : ℝ := Real.sqrt (∑ t, g t ^ 2) / Real.sqrt d

/-- The scaled radius is measurable, so that averages over the radii are defined. -/
@[fun_prop]
theorem measurable_radius {d : ℕ} : Measurable (radius (d := d)) := by
  unfold radius; fun_prop

/-- A normal vector is its scaled radius times an independent point of the sphere. -/
theorem map_radius_mul {d : ℕ} (hd : 1 ≤ d) :
    Measure.map (fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun s => radius p.1 * p.2 s)
      ((normalLaw d).prod (sphereLaw d)) = normalLaw d := by
  have hm : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun s => radius p.1 * p.2 s := by
    have := measurable_radius (d := d)
    fun_prop
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF hm, lintegral_prod _ (Measurable.aemeasurable (by fun_prop)),
    lintegral_normalLaw_eq_haar ⟨0, hd⟩ F hF]
  refine lintegral_congr fun g => ?_
  rw [← haar_row_law hd ⟨0, hd⟩, lintegral_map]
  · refine lintegral_congr fun U => ?_
    congr 1
    ext s
    have : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
    unfold radius
    field_simp
  · exact (hF.comp hm).comp measurable_prodMk_left
  · exact Measurable.of_eval fun s => (measurable_haar_entry _ s).const_mul _

/-- The polar form of the block law `γ`: independent radii and independent directions in the
blocks. -/
theorem lintegral_pi_normalLaw {κ : Type} [Fintype κ] {d : ℕ} (hd : 1 ≤ d)
    (F : (κ → Fin d → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ x, F x ∂(Measure.pi fun _ : κ => normalLaw d) =
      ∫⁻ g, ∫⁻ z, F (fun i s => radius (g i) * z i s) ∂(Measure.pi fun _ : κ => sphereLaw d)
        ∂(Measure.pi fun _ : κ => normalLaw d) := by
  have hr := measurable_radius (d := d)
  have hm : Measurable fun p : (Fin d → ℝ) × (Fin d → ℝ) => fun s => radius p.1 * p.2 s := by
    fun_prop
  have hM : Measurable fun p : (κ → Fin d → ℝ) × (κ → Fin d → ℝ) =>
      fun i s => radius (p.1 i) * p.2 i s := by
    fun_prop
  have h1 := Measure.pi_map_pi (μ := fun _ : κ => (normalLaw d).prod (sphereLaw d))
    (f := fun _ p => fun s => radius p.1 * p.2 s)
    (hμ := fun _ => by rw [map_radius_mul hd]; infer_instance) (fun _ => hm.aemeasurable)
  simp_rw [map_radius_mul hd] at h1
  have h2 := measurePreserving_arrowProdEquivProdArrow (Fin d → ℝ) (Fin d → ℝ) κ
    (fun _ => normalLaw d) (fun _ => sphereLaw d)
  rw [← lintegral_prod (fun p : (κ → Fin d → ℝ) × (κ → Fin d → ℝ) =>
    F (fun i s => radius (p.1 i) * p.2 i s)) (Measurable.aemeasurable (by fun_prop)), ← h2.map_eq,
    lintegral_map (by fun_prop) h2.measurable, ← h1, lintegral_map hF (by fun_prop)]
  rfl

end SharpLossBarrierAveragingAnyFixedNumberJointly
