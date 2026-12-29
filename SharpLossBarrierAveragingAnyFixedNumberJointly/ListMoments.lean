/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussHaar
public import SharpLossBarrierAveragingAnyFixedNumberJointly.ListMatch
public import SharpLossBarrierAveragingAnyFixedNumberJointly.ListsMean
public import SharpLossBarrierAveragingAnyFixedNumberJointly.OpNorm
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean of the weighted second moments

For lists of points of the sphere, the expected second moment matrix with the trimmed weights is
entrywise close to `E[W z zᵀ]`, as in the proof of (10) in Section 3 of the written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory

section

variable {k m d : ℕ}

/-- The lists of points of the sphere that a batch uses. -/
abbrev sphereLists (k m d : ℕ) : Measure (Fin k → Fin m → Fin d → ℝ) := listLaw k m (sphereLaw d)

theorem ae_sphereLists (hd : 1 ≤ d) :
    ∀ᵐ y ∂sphereLists k m d, ∀ i x, ∑ s, y i x s ^ 2 = (d : ℝ) := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro x
  have h1 := measurePreserving_eval (fun _ : Fin k => Measure.pi fun _ : Fin m => sphereLaw d) i
  have h2 := measurePreserving_eval (fun _ : Fin m => sphereLaw d) x
  exact (h2.comp h1).quasiMeasurePreserving.ae (sphere_norm hd)

theorem ae_tuple (hd : 1 ≤ d) :
    ∀ᵐ z ∂tupleLaw k (sphereLaw d), ∀ i, ∑ s, z i s ^ 2 = (d : ℝ) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin k => sphereLaw d) i).quasiMeasurePreserving.ae
    (sphere_norm hd)

variable {w : (Fin k → Fin d → ℝ) → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
  (hw1 : ∫⁻ z, ENNReal.ofReal (w z) ∂tupleLaw k (sphereLaw d) ≤ 1)

/-- The matrix `E[W z zᵀ]` for a tuple `z` of points of the sphere. -/
def tiltedMoment (w : (Fin k → Fin d → ℝ) → ℝ) : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  Matrix.of fun u v => ∫ z, w z * (z u.1 u.2 * z v.1 v.2) ∂tupleLaw k (sphereLaw d)

theorem measurable_weightMat {T : (Fin k → Fin m → Fin d → ℝ) → (Fin k → Fin m) → ℝ}
    (hT : ∀ e, Measurable fun y => T y e) (u v : Fin k × Fin d) :
    Measurable fun y => weightMat (T y) y u v := by
  simp only [weightMat, Matrix.of_apply]
  refine (Finset.measurable_sum _ fun e _ => (hT e).mul ?_).div_const _
  fun_prop

include hw hw0 hw1 in
theorem integrable_weight_mul (hd : 1 ≤ d) (u v : Fin k × Fin d) :
    Integrable (fun z => w z * (z u.1 u.2 * z v.1 v.2)) (tupleLaw k (sphereLaw d)) := by
  refine ((integrable_weight _ hw hw0 hw1).mul_const (d : ℝ)).mono'
    (hw.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_tuple hd] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 z)]
  exact mul_le_mul_of_nonneg_left (abs_coord_mul_le (hz _) (hz _) _ _) (hw0 z)

include hw hw0 hw1 in
/-- Before trimming the expectation is exact, since there are `m^k` edges. -/
theorem integral_weightMat (hk : 1 ≤ k) (hm : 1 ≤ m) (hd : 1 ≤ d) (u v : Fin k × Fin d) :
    Integrable (fun y => weightMat (edgeWeight w y) y u v) (sphereLists k m d) ∧
    ∫ y, weightMat (edgeWeight w y) y u v ∂sphereLists k m d = tiltedMoment w u v := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpick : ∀ e : Fin k → Fin m, MeasurePreserving (pick e) (sphereLists k m d)
      (tupleLaw k (sphereLaw d)) := fun e => ⟨measurable_pick e, map_pick _ e⟩
  let f : (Fin k → Fin d → ℝ) → ℝ := fun z => w z * (z u.1 u.2 * z v.1 v.2)
  have hfm : Measurable f := hw.mul (by fun_prop)
  have hfi : Integrable f (tupleLaw k (sphereLaw d)) := integrable_weight_mul hw hw0 hw1 hd u v
  have h1 : ∀ y : Fin k → Fin m → Fin d → ℝ, weightMat (edgeWeight w y) y u v =
      (∑ e : Fin k → Fin m, f (pick e y) / (m : ℝ) ^ (k - 1)) / m := by
    intro y
    rw [weightMat, Matrix.of_apply]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [edgeWeight, f, pick]
    ring
  have hi : ∀ e : Fin k → Fin m, Integrable (fun y => f (pick e y) / (m : ℝ) ^ (k - 1))
      (sphereLists k m d) := fun e => ((hpick e).integrable_comp_of_integrable hfi).div_const _
  simp only [h1]
  refine ⟨(integrable_finsetSum _ fun e _ => hi e).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun e _ => hi e]
  have h2 : ∀ e : Fin k → Fin m, ∫ y, f (pick e y) / (m : ℝ) ^ (k - 1) ∂sphereLists k m d =
      tiltedMoment w u v / (m : ℝ) ^ (k - 1) := by
    intro e
    rw [integral_div, tiltedMoment, Matrix.of_apply, ← (hpick e).map_eq,
      integral_map (measurable_pick e).aemeasurable hfm.aestronglyMeasurable]
  simp only [h2]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  push_cast
  rw [pow_succ]
  field_simp

include hw hw0 hw1 in
/-- The cost of trimming in each entry of the mean second moment. -/
theorem abs_integral_trimmed_sub_le (hk : 1 ≤ k) (hm : 1 ≤ m) (hd : 1 ≤ d) (δ : ℝ) {B : ℝ}
    (hB : ∫ y, ∑ e, (edgeWeight w y e - listTrim δ (edgeWeight w y) e) ∂sphereLists k m d ≤ m * B)
    (u v : Fin k × Fin d) :
    |∫ y, weightMat (listTrim δ (edgeWeight w y)) y u v ∂sphereLists k m d - tiltedMoment w u v| ≤
      d * B := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨hi1, hmean⟩ := integral_weightMat (m := m) hw hw0 hw1 hk hm hd u v
  have hu := fun y => edgeWeight_nonneg (m := m) hw0 y
  have hT := measurable_trimmed_edgeWeight (m := m) hw δ
  have hloss : Integrable (fun y => ∑ e : Fin k → Fin m,
      (edgeWeight w y e - listTrim δ (edgeWeight w y) e)) (sphereLists k m d) := by
    refine integrable_finsetSum _ fun e _ => ?_
    refine (integrable_edgeWeight _ hw hw0 hw1 e).sub ?_
    refine (integrable_edgeWeight _ hw hw0 hw1 e).mono' (hT e).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (listTrim_nonneg (hu y) e)]
    exact listTrim_le (hu y) e
  have hdiff : ∀ᵐ y ∂sphereLists k m d, ‖weightMat (listTrim δ (edgeWeight w y)) y u v -
      weightMat (edgeWeight w y) y u v‖ ≤
      d / m * ∑ e : Fin k → Fin m, (edgeWeight w y e - listTrim δ (edgeWeight w y) e) := by
    filter_upwards [ae_sphereLists hd] with y hy
    have h1 : weightMat (listTrim δ (edgeWeight w y)) y u v - weightMat (edgeWeight w y) y u v =
        (∑ e, (listTrim δ (edgeWeight w y) e - edgeWeight w y e) *
          (y u.1 (e u.1) u.2 * y v.1 (e v.1) v.2)) / m := by
      rw [weightMat, weightMat, Matrix.of_apply, Matrix.of_apply, ← sub_div,
        ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [h1, Real.norm_eq_abs, abs_div, abs_of_pos hm0, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (listTrim_le (hu y) e)), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_coord_mul_le (hy _ _) (hy _ _) _ _)
      (sub_nonneg.mpr (listTrim_le (hu y) e))
  have hmeas := measurable_weightMat hT u v
  have hi3 : Integrable (fun y => weightMat (listTrim δ (edgeWeight w y)) y u v -
      weightMat (edgeWeight w y) y u v) (sphereLists k m d) :=
    (hloss.const_mul _).mono' (hmeas.sub (measurable_weightMat
      (measurable_edgeWeight hw) u v)).aestronglyMeasurable hdiff
  have hi2 : Integrable (fun y => weightMat (listTrim δ (edgeWeight w y)) y u v)
      (sphereLists k m d) := by
    have := hi3.add hi1
    refine this.congr (Filter.Eventually.of_forall fun y => ?_)
    simp
  rw [← hmean, ← integral_sub hi2 hi1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hloss.const_mul _) hdiff).trans ?_
  rw [integral_const_mul]
  calc d / m * ∫ y, ∑ e, (edgeWeight w y e - listTrim δ (edgeWeight w y) e) ∂sphereLists k m d ≤
      d / m * (m * B) := by gcongr
    _ = d * B := by field_simp

include hw hw0 hw1 in
/-- The mean of the missing weight, which is the error term of the rounding theorem. -/
theorem integral_deficit_le (hk : 1 ≤ k) (hm : 1 ≤ m) (δ : ℝ) {B τ : ℝ}
    (hτ : 1 - τ ≤ ∫ z, w z ∂tupleLaw k (sphereLaw d))
    (hB : ∫ y, ∑ e, (edgeWeight w y e - listTrim δ (edgeWeight w y) e) ∂sphereLists k m d ≤ m * B) :
    ∫ y, (m - ∑ e, listTrim δ (edgeWeight w y) e) / m ∂sphereLists k m d ≤ τ + B := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hu := fun y => edgeWeight_nonneg (m := m) hw0 y
  have hie := integrable_edgeWeight (m := m) (sphereLaw d) hw hw0 hw1
  have hloss : Integrable (fun y => ∑ e : Fin k → Fin m,
      (edgeWeight w y e - listTrim δ (edgeWeight w y) e)) (sphereLists k m d) := by
    refine integrable_finsetSum _ fun e _ => ?_
    refine (hie e).sub ?_
    refine (hie e).mono' (measurable_trimmed_edgeWeight hw δ e).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (listTrim_nonneg (hu y) e)]
    exact listTrim_le (hu y) e
  have hi : Integrable (fun y => ∑ e : Fin k → Fin m, edgeWeight w y e) (sphereLists k m d) :=
    integrable_finsetSum _ fun e _ => hie e
  have h1 : ∀ y : Fin k → Fin m → Fin d → ℝ, (m - ∑ e, listTrim δ (edgeWeight w y) e : ℝ) =
      m - ∑ e, edgeWeight w y e +
        ∑ e, (edgeWeight w y e - listTrim δ (edgeWeight w y) e) := fun y => by
    rw [Finset.sum_sub_distrib]; ring
  have hi2 : Integrable (fun y => (m : ℝ) - ∑ e : Fin k → Fin m, edgeWeight w y e)
      (sphereLists k m d) := (integrable_const _).sub hi
  simp only [h1]
  rw [integral_div, integral_add hi2 hloss, integral_sub (integrable_const _) hi, integral_const,
    probReal_univ, one_smul, div_le_iff₀ hm0, integral_finsetSum _ fun e _ => hie e]
  simp only [integral_edgeWeight (sphereLaw d) hw]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  have h2 : ((m ^ k : ℕ) : ℝ) * ((∫ z, w z ∂tupleLaw k (sphereLaw d)) / (m : ℝ) ^ (k - 1)) =
      m * ∫ z, w z ∂tupleLaw k (sphereLaw d) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    push_cast
    rw [pow_succ]
    field_simp
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left hτ hm0.le
  linarith

end

section Norm

open scoped Matrix.Norms.L2Operator

/-- A bound for all bilinear forms of the blocks bounds the operator norm, as in the end of the
proof of (10). -/
theorem opNorm_le_of_block_forms {k d : ℕ} (G : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ (i l : Fin k) (x y : Fin d → ℝ),
      |∑ s, ∑ t, x s * G (i, s) (l, t) * y t| ≤
        C * Real.sqrt (∑ s, x s ^ 2) * Real.sqrt (∑ t, y t ^ 2)) : ‖G‖ ≤ k * C := by
  refine opNorm_le_of_sum_sq G (by positivity) fun v => ?_
  set a : Fin k × Fin d → ℝ := G.mulVec v with ha
  set A := ∑ u, a u ^ 2 with hA
  set B := ∑ u, v u ^ 2 with hB
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let na : Fin k → ℝ := fun i => Real.sqrt (∑ s, a (i, s) ^ 2)
  let nv : Fin k → ℝ := fun i => Real.sqrt (∑ s, v (i, s) ^ 2)
  have hna : ∑ i, na i ^ 2 = A := by
    rw [hA, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnv : ∑ i, nv i ^ 2 = B := by
    rw [hB, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h1 : A = ∑ i, ∑ l, ∑ s, ∑ t, a (i, s) * G (i, s) (l, t) * v (l, t) := by
    rw [hA, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : a (i, s) = ∑ l, ∑ t, G (i, s) (l, t) * v (l, t) := by
      rw [ha, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [sq]
    nth_rewrite 2 [h2]
    simp only [Finset.mul_sum, mul_assoc]
  have h2 : A ≤ C * ((∑ i, na i) * ∑ l, nv l) := by
    calc A ≤ ∑ i, ∑ l, C * na i * nv l := by
          rw [h1]
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
            (le_abs_self _).trans (h i l (fun s => a (i, s)) fun t => v (l, t))
      _ = _ := by
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
  have h3 : (∑ i, na i) ^ 2 ≤ k * A := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := na)
    rwa [Finset.card_univ, Fintype.card_fin, hna] at this
  have h4 : (∑ i, nv i) ^ 2 ≤ k * B := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := nv)
    rwa [Finset.card_univ, Fintype.card_fin, hnv] at this
  have h5 : A ^ 2 ≤ C ^ 2 * ((k * A) * (k * B)) := by
    calc A ^ 2 ≤ (C * ((∑ i, na i) * ∑ l, nv l)) ^ 2 := pow_le_pow_left₀ hA0 h2 2
      _ = C ^ 2 * ((∑ i, na i) ^ 2 * (∑ l, nv l) ^ 2) := by ring
      _ ≤ _ := by gcongr
  rcases hA0.eq_or_lt with h6 | h6
  · rw [← h6]; positivity
  · have h7 : A * A ≤ A * ((k * C) ^ 2 * B) := by nlinarith
    exact le_of_mul_le_mul_left h7 h6

end Norm

end SharpLossBarrierAveragingAnyFixedNumberJointly
