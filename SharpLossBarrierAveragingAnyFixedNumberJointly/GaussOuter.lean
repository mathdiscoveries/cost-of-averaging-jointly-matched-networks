/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussRadial
public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussScore
public import Mathlib.Analysis.Convex.Integral

/-!
# The mean of the likelihood on the product of spheres

The bound (2) of Section 1 of the written proof: when `T ≥ b I` with `0 < b ≤ 1`, replacing normal
blocks by points of the sphere costs at most a factor `exp (C / b)`, by Jensen's inequality over the
independent radii. The constant `C` depends only on a bound for the number of blocks.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory Matrix

/-- `T ≥ b I` gives `T⁻¹ ≤ I / b`, which bounds the cross terms in the proof of (2). -/
theorem inv_quadratic_le {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : T.PosDef) {b : ℝ} (hb : 0 < b) (hS : (T - b • 1).PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ T⁻¹ *ᵥ x ≤ (x ⬝ᵥ x) / b := by
  set y := T⁻¹ *ᵥ x with hy
  have h1 : T *ᵥ y = x := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ hT.det_pos.ne'.isUnit, one_mulVec]
  have h2 := hS.dotProduct_mulVec_nonneg y
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul, h1] at h2
  rw [dotProduct_comm y x] at h2
  have h3 : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    simpa [dotProduct, sq] using this
  have h4 : 0 ≤ y ⬝ᵥ y := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h5 : 0 ≤ x ⬝ᵥ x := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [le_div_iff₀ hb]
  by_contra hc
  push Not at hc
  have h6 : 0 < x ⬝ᵥ y := by
    by_contra h
    push Not at h
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 h5, mul_pos h6 hb]

/-- Jensen's inequality for the exponential, without assuming the exponential integrable. -/
theorem ofReal_exp_integral_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  by_cases h : Integrable (fun x => Real.exp (f x)) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal h (.of_forall fun x => Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (.of_forall fun x => Set.mem_univ _) hf h)
  · have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ = ⊤ := by
      by_contra h2
      refine h ⟨Real.continuous_exp.comp_aestronglyMeasurable hf.1, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => Real.exp_nonneg _)]
      exact lt_top_iff_ne_top.2 h2
    rw [h1]; exact le_top

/-- The sum over the entries of block `(i, l)` of a quadratic form at the blocks of `z`. -/
def blockForm {κ : Type} {d : ℕ} (P : Matrix (κ × Fin d) (κ × Fin d) ℝ) (z : κ → Fin d → ℝ)
    (i l : κ) : ℝ :=
  ∑ s, ∑ t, z i s * P (i, s) (l, t) * z l t

/-- The dependence of the score on the radii, needed to integrate them out. -/
theorem score_mul_radii {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (r : κ → ℝ) (z : κ → Fin d → ℝ) :
    score T (fun i s => r i * z i s) = -Real.log T.det / 2 +
      (∑ i, r i * r i * ∑ s, z i s ^ 2 - ∑ i, ∑ l, r i * r l * blockForm T⁻¹ z i l) / 2 := by
  have h1 : ∑ u : κ × Fin d, ∑ v : κ × Fin d,
      r u.1 * z u.1 u.2 * (1 - T⁻¹) u v * (r v.1 * z v.1 v.2) =
      ∑ i, r i * r i * ∑ s, z i s ^ 2 - ∑ i, ∑ l, r i * r l * blockForm T⁻¹ z i l := by
    have h2 : ∀ u v : κ × Fin d, r u.1 * z u.1 u.2 * (1 - T⁻¹) u v * (r v.1 * z v.1 v.2) =
        (if u = v then r u.1 * z u.1 u.2 * (r v.1 * z v.1 v.2) else 0) -
          r u.1 * z u.1 u.2 * T⁻¹ u v * (r v.1 * z v.1 v.2) := by
      intro u v
      rw [Matrix.sub_apply, one_apply]
      split_ifs <;> ring
    simp_rw [h2, Finset.sum_sub_distrib]
    congr 1
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fintype.sum_prod_type,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
    · simp only [Fintype.sum_prod_type, blockForm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun t _ => by ring
  unfold score
  rw [h1]

/-- Products of two radii are integrable, so the exponent in Jensen's inequality has a mean. -/
theorem integrable_radius_mul {κ : Type} [Fintype κ] {d : ℕ} (i l : κ) :
    Integrable (fun g : κ → Fin d → ℝ => radius (g i) * radius (g l))
      (Measure.pi fun _ : κ => normalLaw d) := by
  have h : ∀ i : κ, MemLp (fun g : κ → Fin d → ℝ => radius (g i)) 2
      (Measure.pi fun _ : κ => normalLaw d) := by
    intro i
    have h1 : MemLp (fun g : Fin d → ℝ => radius g) 2 (normalLaw d) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_radius_sq d)
    exact h1.comp_measurePreserving (measurePreserving_eval (fun _ : κ => normalLaw d) i)
  exact (h i).integrable_mul (h l)

/-- The within-block terms keep their mean, and a cross term is multiplied by `(E R)²`. -/
theorem integral_radius_mul {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (hd : 1 ≤ d)
    (i l : κ) :
    ∫ g, radius (g i) * radius (g l) ∂(Measure.pi fun _ : κ => normalLaw d) =
      if i = l then 1 else (∫ g, radius g ∂normalLaw d) ^ 2 := by
  split_ifs with h
  · subst h
    have := integral_comp_eval (μ := fun _ : κ => normalLaw d) (i := i)
      (f := fun g : Fin d → ℝ => radius g ^ 2) (Measurable.aestronglyMeasurable (by fun_prop))
    rw [← integral_radius_sq hd, ← this]
    exact integral_congr_ae (.of_forall fun g => (sq _).symm)
  · have hp : ∀ g : κ → Fin d → ℝ, radius (g i) * radius (g l) =
        ∏ j, (if j = i ∨ j = l then radius (g j) else 1) := by
      intro g
      rw [← Finset.prod_filter, show (Finset.univ.filter fun j => j = i ∨ j = l) = {i, l} by
        ext j; simp, Finset.prod_pair h]
    simp_rw [hp]
    rw [integral_fintype_prod_eq_prod
      (f := fun j (g : Fin d → ℝ) => if j = i ∨ j = l then radius g else 1)]
    have h2 : ∀ j, ∫ g : Fin d → ℝ, (if j = i ∨ j = l then radius g else 1) ∂normalLaw d =
        if j = i ∨ j = l then ∫ g, radius g ∂normalLaw d else 1 := by
      intro j; split_ifs <;> simp
    simp_rw [h2]
    rw [← Finset.prod_filter, show (Finset.univ.filter fun j => j = i ∨ j = l) = {i, l} by
        ext j; simp, Finset.prod_pair h, sq]

/-- The mean over the radii of the score is at least the score at the directions, up to `O(1/b)`.
This is the exponent estimate in the proof of (2). -/
theorem score_le_integral_radii {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) {b : ℝ} (hb : 0 < b)
    (hS : (T - b • 1).PosSemidef) (z : κ → Fin d → ℝ) (hz : ∀ i, ∑ s, z i s ^ 2 = d) :
    Integrable (fun g : κ → Fin d → ℝ => score T (fun i s => radius (g i) * z i s))
        (Measure.pi fun _ : κ => normalLaw d) ∧
      score T z - fourthMoment * Fintype.card κ / (2 * b) ≤
        ∫ g, score T (fun i s => radius (g i) * z i s) ∂(Measure.pi fun _ : κ => normalLaw d) := by
  set γ := Measure.pi fun _ : κ => normalLaw d
  set m := ∫ g, radius g ∂normalLaw d with hm
  set Q := blockForm T⁻¹ z with hQ
  have hi1 : Integrable (fun g : κ → Fin d → ℝ =>
      ∑ i, radius (g i) * radius (g i) * ∑ s, z i s ^ 2) γ :=
    integrable_finsetSum _ fun i _ => (integrable_radius_mul i i).mul_const _
  have hi2 : Integrable (fun g : κ → Fin d → ℝ =>
      ∑ i, ∑ l, radius (g i) * radius (g l) * Q i l) γ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
      (integrable_radius_mul i l).mul_const _
  simp_rw [fun g : κ → Fin d → ℝ => score_mul_radii T (fun i => radius (g i)) z]
  refine ⟨(integrable_const _).add ((hi1.sub hi2).div_const 2), ?_⟩
  have hs : ∫ g : κ → Fin d → ℝ, (-Real.log T.det / 2 +
      (∑ i, radius (g i) * radius (g i) * ∑ s, z i s ^ 2 -
        ∑ i, ∑ l, radius (g i) * radius (g l) * Q i l) / 2) ∂γ = -Real.log T.det / 2 +
      ((∫ g : κ → Fin d → ℝ, ∑ i, radius (g i) * radius (g i) * ∑ s, z i s ^ 2 ∂γ) -
        ∫ g : κ → Fin d → ℝ, ∑ i, ∑ l, radius (g i) * radius (g l) * Q i l ∂γ) / 2 := by
    have h0 := integral_add (μ := γ) (integrable_const (-Real.log T.det / 2))
      ((hi1.sub hi2).div_const 2)
    simp only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, one_mul] at h0
    rw [← integral_sub hi1 hi2, ← integral_div]
    exact h0
  rw [hs, integral_finsetSum _ fun i _ => (integrable_radius_mul i i).mul_const _,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ =>
      (integrable_radius_mul i l).mul_const _]
  have h1 : ∀ i, ∫ g : κ → Fin d → ℝ, ∑ l, radius (g i) * radius (g l) * Q i l ∂γ =
      m ^ 2 * ∑ l, Q i l + (1 - m ^ 2) * Q i i := by
    intro i
    rw [integral_finsetSum _ fun l _ => (integrable_radius_mul i l).mul_const _]
    have h2 : ∀ l, ∫ g : κ → Fin d → ℝ, radius (g i) * radius (g l) * Q i l ∂γ =
        m ^ 2 * Q i l + if i = l then (1 - m ^ 2) * Q i l else 0 := by
      intro l
      rw [integral_mul_const, integral_radius_mul hd]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  have h1' : ∀ i, ∫ g : κ → Fin d → ℝ, radius (g i) * radius (g i) * ∑ s, z i s ^ 2 ∂γ =
      ∑ s, z i s ^ 2 := by
    intro i
    rw [integral_mul_const, integral_radius_mul hd]
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun i _ => h1' i]
  have h3 : score T z = -Real.log T.det / 2 +
      (∑ i, ∑ s, z i s ^ 2 - ∑ i, ∑ l, Q i l) / 2 := by
    have := score_mul_radii T (fun _ => 1) z
    simpa using this
  have h4 : 0 ≤ ∑ i, ∑ l, Q i l := by
    have h5 := hT.inv.posSemidef.dotProduct_mulVec_nonneg (fun u : κ × Fin d => z u.1 u.2)
    simp only [star_trivial] at h5
    rw [← sum_mul_mul_eq_dotProduct] at h5
    simp only [Fintype.sum_prod_type] at h5
    refine h5.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    simp only [hQ, blockForm]
    exact Finset.sum_comm
  have h6 : ∀ i, Q i i ≤ d / b := by
    intro i
    have h7 := inv_quadratic_le hT hb hS (fun u : κ × Fin d => if u.1 = i then z u.1 u.2 else 0)
    have h8 : (fun u : κ × Fin d => if u.1 = i then z u.1 u.2 else 0) ⬝ᵥ
        (fun u : κ × Fin d => if u.1 = i then z u.1 u.2 else 0) = d := by
      rw [← hz i]
      simp only [dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i (by intro j _ hj; simp [hj]) (by simp)]
      simp [sq]
    have h9 : (fun u : κ × Fin d => if u.1 = i then z u.1 u.2 else 0) ⬝ᵥ T⁻¹ *ᵥ
        (fun u : κ × Fin d => if u.1 = i then z u.1 u.2 else 0) = Q i i := by
      rw [← sum_mul_mul_eq_dotProduct]
      simp only [Fintype.sum_prod_type, hQ, blockForm]
      rw [Finset.sum_eq_single i (by intro j _ hj; simp [hj]) (by simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single i (by intro j _ hj; simp [hj]) (by simp)]
      simp
    rwa [h8, h9] at h7
  have hd' : (0 : ℝ) < d := by positivity
  have h10 : 0 ≤ 1 - m ^ 2 := by
    have h11 := integral_radius_le hd
    have h12 : 0 ≤ m := integral_nonneg fun g => radius_nonneg g
    nlinarith
  have h13 : 1 - m ^ 2 ≤ fourthMoment / d := by
    have h14 := integral_radius_ge hd
    have h15 : fourthMoment / (2 * d) = fourthMoment / d / 2 := by rw [div_div, mul_comm]
    rw [h15] at h14
    nlinarith [sq_nonneg (1 - m)]
  have h16 : (1 - m ^ 2) * ∑ i, Q i i ≤ fourthMoment * Fintype.card κ / b := by
    calc (1 - m ^ 2) * ∑ i, Q i i ≤ (1 - m ^ 2) * ∑ _i : κ, (d : ℝ) / b :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h6 i) h10
      _ ≤ fourthMoment / d * ∑ _i : κ, (d : ℝ) / b :=
          mul_le_mul_of_nonneg_right h13 (Finset.sum_nonneg fun _ _ => by positivity)
      _ = fourthMoment * Fintype.card κ / b := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
  rw [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h17 : fourthMoment * Fintype.card κ / (2 * b) = fourthMoment * Fintype.card κ / b / 2 := by
    rw [div_div, mul_comm b 2]
  rw [h17]
  nlinarith [mul_nonneg h10 h4]

/-- The bound (2) of Section 1: the mean of the likelihood over the product of spheres is at most
`exp (C / b)` when `T ≥ b I`. -/
theorem lintegral_exp_score_le (m : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ ≤ m → ∀ d : ℕ, 1 ≤ d →
      ∀ T : Matrix (κ × Fin d) (κ × Fin d) ℝ, T.PosDef → UnitBlocks T → ∀ b : ℝ, 0 < b →
        b ≤ 1 → (T - b • 1).PosSemidef →
          ∫⁻ z, ENNReal.ofReal (Real.exp (score T z)) ∂(Measure.pi fun _ : κ => sphereLaw d) ≤
            ENNReal.ofReal (Real.exp (C / b)) := by
  refine ⟨fourthMoment * m / 2 + 1, by have := fourthMoment_nonneg; positivity, ?_⟩
  intro κ _ _ hκ d hd T hT _ b hb _ hS
  set μ := Measure.pi fun _ : κ => sphereLaw d with hμ
  set γ := Measure.pi fun _ : κ => normalLaw d with hγ
  set c := fourthMoment * Fintype.card κ / (2 * b) with hc
  have h1 : ∫⁻ x, ENNReal.ofReal (Real.exp (score T x)) ∂γ = 1 := by
    have := (isProbabilityMeasure_tiltLaw hT).measure_univ
    rwa [tiltLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have h2 : ∫⁻ z, ENNReal.ofReal (Real.exp (-c)) * ENNReal.ofReal (Real.exp (score T z)) ∂μ ≤
      1 := by
    rw [← h1, hγ, lintegral_pi_normalLaw hd _ (by fun_prop), lintegral_lintegral_swap
      (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
    refine lintegral_mono_ae ?_
    have hz : ∀ᵐ z ∂μ, ∀ i, ∑ s, z i s ^ 2 = (d : ℝ) := by
      rw [ae_all_iff]
      exact fun i => (Measure.tendsto_eval_ae_ae
        (μ := fun _ : κ => sphereLaw d) (i := i)).eventually (sphere_norm hd)
    filter_upwards [hz] with z hz
    obtain ⟨h3, h4⟩ := score_le_integral_radii hd hT hb hS z hz
    refine le_trans ?_ (ofReal_exp_integral_le h3)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  rw [lintegral_const_mul _ (by fun_prop)] at h2
  have h5 : c ≤ (fourthMoment * m / 2 + 1) / b := by
    rw [hc, ← div_div, div_le_div_iff_of_pos_right hb]
    have h6 : (Fintype.card κ : ℝ) ≤ m := by exact_mod_cast hκ
    nlinarith [mul_le_mul_of_nonneg_left h6 fourthMoment_nonneg]
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (score T z)) ∂μ
      = ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal (Real.exp (-c)) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (score T z)) ∂μ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        simp
    _ ≤ ENNReal.ofReal (Real.exp c) * 1 := mul_le_mul_right h2 _
    _ ≤ ENNReal.ofReal (Real.exp ((fourthMoment * m / 2 + 1) / b)) := by
        rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h5)

end SharpLossBarrierAveragingAnyFixedNumberJointly
