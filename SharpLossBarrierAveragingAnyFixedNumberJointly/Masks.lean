/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Defs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moments of the dropout masks

The masks take finitely many values, so every function of them is integrable. The file computes the
first two moments of weighted sums of mask entries, which Section 4 of the written proof uses.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory

/-- The masks of all layers have a probability law, so averages over them are expectations. -/
theorem isProbabilityMeasure_maskLaw {a : ℝ} (ha : 0 < a) : IsProbabilityMeasure (maskLaw a) := by
  constructor
  have h1 : 0 ≤ 1 / (1 + a) := by positivity
  have h2 : 0 ≤ a / (1 + a) := by positivity
  simp only [maskLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_one]
  congr 1
  field_simp

/-- Integrability of every function of one mask entry. -/
theorem integrable_maskLaw {a : ℝ} (f : ℝ → ℝ) : Integrable f (maskLaw a) := by
  unfold maskLaw
  refine Integrable.add_measure ?_ ?_ <;>
    exact Integrable.smul_measure (integrable_dirac (by finiteness)) ENNReal.ofReal_ne_top

theorem integral_maskLaw {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, f x ∂(maskLaw a) = 1 / (1 + a) * f (1 + a) + a / (1 + a) * f 0 := by
  have h1 : 0 ≤ 1 / (1 + a) := by positivity
  have h2 : 0 ≤ a / (1 + a) := by positivity
  unfold maskLaw
  rw [integral_add_measure
    (Integrable.smul_measure (integrable_dirac (by finiteness)) ENNReal.ofReal_ne_top)
    (Integrable.smul_measure (integrable_dirac (by finiteness)) ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul]

/-- The finite support of the masks, in the form that passes to product measures. -/
theorem ae_maskLaw {a : ℝ} : ∀ᵐ x ∂(maskLaw a), x ∈ ({1 + a, 0} : Set ℝ) := by
  unfold maskLaw
  rw [ae_add_measure_iff]
  have h : ∀ y ∈ ({1 + a, 0} : Set ℝ), ∀ᵐ x ∂(Measure.dirac y), x ∈ ({1 + a, 0} : Set ℝ) :=
    fun y hy => (ae_dirac_iff (p := fun x => x ∈ ({1 + a, 0} : Set ℝ))
      (Set.toFinite ({1 + a, 0} : Set ℝ)).measurableSet).mpr hy
  exact ⟨Measure.ae_smul_measure (h _ (by simp)) _, Measure.ae_smul_measure (h _ (by simp)) _⟩

/-- A finite measure that is carried by a finite set integrates every function. -/
theorem integrable_of_ae_mem_finite {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : Set α} (hs : s.Finite) (h : ∀ᵐ x ∂μ, x ∈ s)
    (f : α → ℝ) : Integrable f μ := by
  have h1 : IntegrableOn f s μ := IntegrableOn.of_finite hs
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem h] at h1

section Layer

variable {n : Type} [Fintype n]

/-- The law of the mask diagonal of one hidden layer. -/
theorem ae_layerLaw {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂(Measure.pi fun _ : n => maskLaw a),
      x ∈ Set.univ.pi fun _ : n => ({1 + a, 0} : Set ℝ) := by
  have := isProbabilityMeasure_maskLaw ha
  have h : ∀ i : n, ∀ᵐ x ∂(Measure.pi fun _ : n => maskLaw a),
      x i ∈ ({1 + a, 0} : Set ℝ) := fun i =>
    (measurePreserving_eval (fun _ : n => maskLaw a) i).quasiMeasurePreserving.ae ae_maskLaw
  filter_upwards [ae_all_iff.mpr h] with x hx i _ using hx i

theorem integrable_layerLaw {a : ℝ} (ha : 0 < a) (f : (n → ℝ) → ℝ) :
    Integrable f (Measure.pi fun _ : n => maskLaw a) := by
  have := isProbabilityMeasure_maskLaw ha
  exact integrable_of_ae_mem_finite (Set.Finite.pi' fun _ => Set.toFinite _)
    ((ae_layerLaw ha).mono fun x hx i => hx i trivial) f

theorem integrable_masks {L : ℕ} {a : ℝ} (ha : 0 < a) (f : (Fin L → n → ℝ) → ℝ) :
    Integrable f (Measure.pi fun _ : Fin L => Measure.pi fun _ : n => maskLaw a) := by
  have := isProbabilityMeasure_maskLaw ha
  have h : ∀ i : Fin L, ∀ᵐ x ∂(Measure.pi fun _ : Fin L => Measure.pi fun _ : n => maskLaw a),
      x i ∈ {y : n → ℝ | ∀ l, y l ∈ ({1 + a, 0} : Set ℝ)} := fun i =>
    (measurePreserving_eval (fun _ : Fin L => Measure.pi fun _ : n => maskLaw a)
      i).quasiMeasurePreserving.ae ((ae_layerLaw ha).mono fun x hx l => hx l trivial)
  exact integrable_of_ae_mem_finite
    (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.toFinite _) (ae_all_iff.mpr h) f

/-- First moment of one mask entry. -/
theorem integral_mask_entry {a : ℝ} (ha : 0 < a) (i : n) :
    ∫ x : n → ℝ, x i ∂(Measure.pi fun _ : n => maskLaw a) = 1 := by
  have := isProbabilityMeasure_maskLaw ha
  rw [integral_comp_eval (μ := fun _ : n => maskLaw a) (i := i) (f := fun y : ℝ => y)
    (integrable_maskLaw _).aestronglyMeasurable, integral_maskLaw ha]
  field_simp
  ring

variable [DecidableEq n] in
/-- Second moments of the mask entries: they are uncorrelated and have variance `a`. -/
theorem integral_mask_mul {a : ℝ} (ha : 0 < a) (i j : n) :
    ∫ x : n → ℝ, x i * x j ∂(Measure.pi fun _ : n => maskLaw a) = 1 + if i = j then a else 0 := by
  have := isProbabilityMeasure_maskLaw ha
  by_cases hij : i = j
  · subst hij
    rw [integral_comp_eval (μ := fun _ : n => maskLaw a) (i := i) (f := fun y : ℝ => y * y)
      (integrable_maskLaw _).aestronglyMeasurable, integral_maskLaw ha, ite_eq_left rfl]
    field_simp
    ring
  · have h : ∀ x : n → ℝ, x i * x j =
        ∏ l, (if l = i then x l else 1) * (if l = j then x l else 1) := by
      intro x
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i,
        Finset.prod_ite_eq' Finset.univ j]
      simp
    simp only [h]
    rw [integral_fintype_prod_eq_prod (μ := fun _ : n => maskLaw a)
      (fun l (y : ℝ) => (if l = i then y else 1) * (if l = j then y else 1)),
      ite_eq_right hij, add_zero]
    refine Finset.prod_eq_one fun l _ => ?_
    rw [integral_maskLaw ha]
    by_cases h1 : l = i
    · have h2 : l ≠ j := fun h2 => hij (h1.symm.trans h2)
      simp only [ite_eq_left h1, ite_eq_right h2]
      field_simp
      ring
    · by_cases h2 : l = j
      · simp only [ite_eq_right h1, ite_eq_left h2]
        field_simp
        ring
      · simp only [ite_eq_right h1, ite_eq_right h2]
        field_simp

theorem integral_mask_sum {a : ℝ} (ha : 0 < a) (b : n → ℝ) :
    ∫ x : n → ℝ, ∑ l, x l * b l ∂(Measure.pi fun _ : n => maskLaw a) = ∑ l, b l := by
  rw [integral_finsetSum _ fun l _ => integrable_layerLaw ha _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_mask_entry ha, one_mul]

variable [DecidableEq n] in
/-- The scalar form of the variance identity `E (Z_j - K_j)² = (a/c) K_j` in Section 4. -/
theorem integral_mask_sum_sq {a : ℝ} (ha : 0 < a) (b : n → ℝ) :
    ∫ x : n → ℝ, (∑ l, x l * b l) ^ 2 ∂(Measure.pi fun _ : n => maskLaw a) =
      (∑ l, b l) ^ 2 + a * ∑ l, b l ^ 2 := by
  have h : ∀ x : n → ℝ, (∑ l, x l * b l) ^ 2 = ∑ l, ∑ m, x l * x m * (b l * b m) := by
    intro x
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  simp only [h]
  rw [integral_finsetSum _ fun l _ => integrable_layerLaw ha _]
  have h2 : ∀ l, ∫ x : n → ℝ, ∑ m, x l * x m * (b l * b m) ∂(Measure.pi fun _ : n => maskLaw a) =
      ∑ m, (b l * b m + if l = m then a * (b l * b m) else 0) := by
    intro l
    rw [integral_finsetSum _ fun m _ => integrable_layerLaw ha _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_mul_const, integral_mask_mul ha]
    split_ifs <;> ring
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by ring

end Layer

end SharpLossBarrierAveragingAnyFixedNumberJointly
