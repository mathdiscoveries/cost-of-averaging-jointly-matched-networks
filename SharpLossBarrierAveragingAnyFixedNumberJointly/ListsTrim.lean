/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Lists
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trimming the weights on independent lists

Section 3 of the written proof removes the edges at a pair of vertices with a large codegree and
lowers the weights at vertices whose degree exceeds one. Here both are done at once, by a
factor for every edge. For any nonnegative weights, `sum_sub_trimmed_le` bounds the loss of weight
in terms of the squares of the codegrees and of the deviations of the degrees from one. The file
`ListsMean.lean` bounds the expected loss.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

section Pointwise

variable {k m : ℕ}

/-- The degree of the vertex `x` of list `i`. -/
def degree (u : (Fin k → Fin m) → ℝ) (i : Fin k) (x : Fin m) : ℝ := ∑ e with e i = x, u e

/-- The codegree of the vertices `x` of list `i` and `y` of list `l`. -/
def codegree (u : (Fin k → Fin m) → ℝ) (i l : Fin k) (x y : Fin m) : ℝ :=
  ∑ e with e i = x ∧ e l = y, u e

/-- The weights after trimming degrees above one and codegrees above `δ`. -/
def listTrim (δ : ℝ) (u : (Fin k → Fin m) → ℝ) (e : Fin k → Fin m) : ℝ :=
  u e * ((∏ i, (max 1 (degree u i (e i)))⁻¹) *
    ∏ q : Fin k × Fin k, if q.1 ≠ q.2 ∧ δ < codegree u q.1 q.2 (e q.1) (e q.2) then 0 else 1)

theorem sum_mul_degree {u : (Fin k → Fin m) → ℝ} (i : Fin k) (g : Fin m → ℝ) :
    ∑ e, u e * g (e i) = ∑ x, degree u i x * g x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun e : Fin k → Fin m => e i) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [degree, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]

theorem sum_mul_codegree {u : (Fin k → Fin m) → ℝ} (i l : Fin k) (g : Fin m → Fin m → ℝ) :
    ∑ e, u e * g (e i) (e l) = ∑ x, ∑ y, codegree u i l x y * g x y := by
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ ×ˢ Finset.univ) (g := fun e : Fin k → Fin m => (e i, e l))
    (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [codegree, Finset.sum_mul]
  have h1 : (Finset.univ.filter fun e : Fin k → Fin m => (e i, e l) = x) =
      Finset.univ.filter fun e : Fin k → Fin m => e i = x.1 ∧ e l = x.2 := by
    ext e; simp [Prod.ext_iff]
  rw [h1]
  exact Finset.sum_congr rfl fun e he => by
    rw [(Finset.mem_filter.mp he).2.1, (Finset.mem_filter.mp he).2.2]

theorem one_sub_prod_le_sum {ι : Type} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i, 0 ≤ a i)
    (h1 : ∀ i, a i ≤ 1) : 1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have h2 : ∏ i ∈ s, a i ≤ 1 := Finset.prod_le_one₀ (fun i _ => h0 i) fun i _ => h1 i
    nlinarith [mul_nonneg (sub_nonneg.mpr (h1 i)) (sub_nonneg.mpr h2), h0 i]

variable {δ : ℝ} {u : (Fin k → Fin m) → ℝ} (hu : ∀ e, 0 ≤ u e)

theorem degFactor_mem (i : Fin k) (x : Fin m) :
    0 ≤ (max 1 (degree u i x))⁻¹ ∧ (max 1 (degree u i x))⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (le_max_left _ _)⟩

theorem codFactor_mem (p : Prop) [Decidable p] :
    (0 : ℝ) ≤ (if p then 0 else 1) ∧ (if p then (0 : ℝ) else 1) ≤ 1 := by
  split_ifs <;> norm_num

include hu

theorem listTrim_nonneg (e : Fin k → Fin m) : 0 ≤ listTrim δ u e :=
  mul_nonneg (hu e) (mul_nonneg (Finset.prod_nonneg fun i _ => (degFactor_mem i _).1)
    (Finset.prod_nonneg fun _ _ => (codFactor_mem _).1))

theorem listTrim_le_deg (e : Fin k → Fin m) (i : Fin k) :
    listTrim δ u e ≤ u e * (max 1 (degree u i (e i)))⁻¹ := by
  refine mul_le_mul_of_nonneg_left ?_ (hu e)
  calc _ ≤ (∏ i, (max 1 (degree u i (e i)))⁻¹) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => (degFactor_mem i _).1)
        exact Finset.prod_le_one₀ (fun _ _ => (codFactor_mem _).1) fun _ _ => (codFactor_mem _).2
    _ ≤ (max 1 (degree u i (e i)))⁻¹ := by
        rw [mul_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        exact mul_le_of_le_one_right (degFactor_mem i _).1
          (Finset.prod_le_one₀ (fun q _ => (degFactor_mem q _).1) fun q _ => (degFactor_mem q _).2)

theorem listTrim_le (e : Fin k → Fin m) : listTrim δ u e ≤ u e := by
  refine mul_le_of_le_one_right (hu e) ?_
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => (degFactor_mem i _).1)
    (Finset.prod_le_one₀ (fun _ _ => (codFactor_mem _).1) fun _ _ => (codFactor_mem _).2)).trans
    (Finset.prod_le_one₀ (fun i _ => (degFactor_mem i _).1) fun i _ => (degFactor_mem i _).2)

theorem degree_trimmed_le (i : Fin k) (x : Fin m) : ∑ e with e i = x, listTrim δ u e ≤ 1 := by
  have h1 : ∑ e with e i = x, listTrim δ u e ≤
      ∑ e with e i = x, u e * (max 1 (degree u i x))⁻¹ := by
    refine Finset.sum_le_sum fun e he => ?_
    have h := listTrim_le_deg (δ := δ) hu e i
    rwa [(Finset.mem_filter.mp he).2] at h
  refine h1.trans ?_
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (le_max_right _ _)

theorem codegree_trimmed_le (hδ : 0 ≤ δ) (i l : Fin k) (x y : Fin m) (hil : i ≠ l) :
    ∑ e with e i = x ∧ e l = y, listTrim δ u e ≤ δ := by
  by_cases h : δ < codegree u i l x y
  · refine (Finset.sum_nonpos fun e he => ?_).trans hδ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp he).2
    refine le_of_eq ?_
    rw [listTrim, Finset.prod_eq_zero (Finset.mem_univ (i, l)), mul_zero, mul_zero]
    simp [hil, h1, h2, h]
  · exact (Finset.sum_le_sum fun e _ => listTrim_le hu e).trans (not_lt.mp h)

/-- The total weight that trimming removes, in terms of the squares that (8) controls. -/
theorem sum_sub_trimmed_le (hδ : 0 < δ) {s : ℝ} (hs : 0 < s) :
    ∑ e, (u e - listTrim δ u e) ≤
      (∑ i, ∑ x, (s + (degree u i x - 1) ^ 2 / s) / 2) +
        ∑ q : Fin k × Fin k,
          if q.1 ≠ q.2 then (∑ x, ∑ y, codegree u q.1 q.2 x y ^ 2) / δ else 0 := by
  have hedge : ∀ e, u e - listTrim δ u e ≤ (∑ i, u e * (1 - (max 1 (degree u i (e i)))⁻¹)) +
      ∑ q : Fin k × Fin k, u e *
        if q.1 ≠ q.2 ∧ δ < codegree u q.1 q.2 (e q.1) (e q.2) then 1 else 0 := by
    intro e
    set a := ∏ i, (max 1 (degree u i (e i)))⁻¹ with ha
    set b := ∏ q : Fin k × Fin k,
      if q.1 ≠ q.2 ∧ δ < codegree u q.1 q.2 (e q.1) (e q.2) then (0 : ℝ) else 1 with hb
    have ha1 := one_sub_prod_le_sum Finset.univ (fun i => (max 1 (degree u i (e i)))⁻¹)
      (fun i => (degFactor_mem i _).1) fun i => (degFactor_mem i _).2
    have hb1 := one_sub_prod_le_sum Finset.univ (fun q : Fin k × Fin k =>
      if q.1 ≠ q.2 ∧ δ < codegree u q.1 q.2 (e q.1) (e q.2) then (0 : ℝ) else 1)
      (fun _ => (codFactor_mem _).1) fun _ => (codFactor_mem _).2
    rw [← ha] at ha1
    rw [← hb] at hb1
    have ha2 : a ≤ 1 := Finset.prod_le_one₀ (fun i _ => (degFactor_mem i _).1)
      fun i _ => (degFactor_mem i _).2
    have hb2 : b ≤ 1 := Finset.prod_le_one₀ (fun _ _ => (codFactor_mem _).1)
      fun q _ => (codFactor_mem _).2
    have hb3 : ∑ q : Fin k × Fin k, ((1 : ℝ) -
        if q.1 ≠ q.2 ∧ δ < codegree u q.1 q.2 (e q.1) (e q.2) then (0 : ℝ) else 1) =
        ∑ q : Fin k × Fin k,
          if q.1 ≠ q.2 ∧ δ < codegree u q.1 q.2 (e q.1) (e q.2) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun q _ => by split_ifs <;> norm_num
    rw [hb3] at hb1
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    have h1 : u e - listTrim δ u e = u e * (1 - a * b) := by rw [listTrim]; ring
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (hu e)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (sub_nonneg.mpr hb2)]
  refine (Finset.sum_le_sum fun e _ => hedge e).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm,
    Finset.sum_comm (s := Finset.univ (α := Fin k → Fin m))
    (t := Finset.univ (α := Fin k × Fin k))]
  refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum fun q _ => ?_)
  · rw [sum_mul_degree i fun x => 1 - (max 1 (degree u i x))⁻¹]
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 : 0 ≤ (s + (degree u i x - 1) ^ 2 / s) / 2 := by positivity
    rcases le_total (degree u i x) 1 with h | h
    · rw [max_eq_left h]; simpa using h1
    · rw [max_eq_right h]
      have h2 : degree u i x * (1 - (degree u i x)⁻¹) = degree u i x - 1 := by
        have : degree u i x ≠ 0 := by linarith
        field_simp
      rw [h2, le_div_iff₀ two_pos, ← sub_nonneg]
      have h3 : s + (degree u i x - 1) ^ 2 / s - (degree u i x - 1) * 2 =
          (s - (degree u i x - 1)) ^ 2 / s := by field_simp; ring
      rw [h3]; positivity
  · by_cases hq : q.1 = q.2
    · simp [hq]
    · rw [ite_eq_left hq]
      have h1 := sum_mul_codegree (u := u) q.1 q.2 fun x y =>
        if δ < codegree u q.1 q.2 x y then 1 else 0
      have h2 : ∑ e, u e * (if q.1 ≠ q.2 ∧ δ < codegree u q.1 q.2 (e q.1) (e q.2) then (1 : ℝ)
          else 0) = ∑ e, u e * if δ < codegree u q.1 q.2 (e q.1) (e q.2) then 1 else 0 :=
        Finset.sum_congr rfl fun e _ => by simp [hq]
      rw [h2, h1, Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · rw [mul_one, le_div_iff₀ hδ, sq]
        exact mul_le_mul_of_nonneg_left h.le (Finset.sum_nonneg fun e _ => hu e)
      · rw [mul_zero]; positivity

end Pointwise

end SharpLossBarrierAveragingAnyFixedNumberJointly
