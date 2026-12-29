/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.NibbleRandom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One round of the nibble

An edge is a `k`-tuple `e : Fin k → ι`, and its vertices are the pairs `(i, e i)`. In one round each
edge is active with probability `η * w e`. An edge survives when no active edge shares a vertex
with it, and its weight is then rescaled so that its mean falls by exactly the factor `1 - η`.
This file computes the mean of each new weight and bounds its growth in one round
(`mean_nextWeight` and `nextWeight_le`). A vertex survives when no active edge contains it. For two
edges at a common vertex, `pair_moment` bounds from above the expected product of the deviations of
their new weights from their conditional means, given whether the vertex survives.
`NibbleExcess.lean` bounds the mean squared deviation of a new degree from its conditional mean of
this kind, and the expected excess of the new degree over one.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The edges through the vertex `(i, x)`. -/
def star (i : Fin k) (x : ι) : Finset (Fin k → ι) := Finset.univ.filter fun e => e i = x

/-- The edges that share a vertex with `e`, including `e` when `0 < k`. -/
def touch (e : Fin k → ι) : Finset (Fin k → ι) := Finset.univ.biUnion fun i => star i (e i)

/-- The probability that no edge of `S` is active. -/
def quiet (w : (Fin k → ι) → ℝ) (η : ℝ) (S : Finset (Fin k → ι)) : ℝ := ∏ a ∈ S, (1 - η * w a)

/-- The weight after one round, before trimming, when `A` is the active set. -/
def nextWeight (w : (Fin k → ι) → ℝ) (η : ℝ) (A : Finset (Fin k → ι)) (e : Fin k → ι) : ℝ :=
  if Disjoint A (touch e) then w e * (1 - η) / quiet w η (touch e) else 0

/-- The degree of `(i, x)` in the weights after one round, before trimming. -/
def nextDegree (w : (Fin k → ι) → ℝ) (η : ℝ) (A : Finset (Fin k → ι)) (i : Fin k) (x : ι) : ℝ :=
  ∑ e ∈ star i x, nextWeight w η A e

/-- What the round needs of its input weights: a fractional matching with activation rate at
most one half. -/
structure RoundInput (w : (Fin k → ι) → ℝ) (η : ℝ) : Prop where
  /-- Weights are nonnegative. -/
  nonneg : ∀ e, 0 ≤ w e
  /-- Weights are at most one. -/
  le_one : ∀ e, w e ≤ 1
  /-- Every degree is at most one. -/
  degree : ∀ i x, ∑ e ∈ star i x, w e ≤ 1
  /-- The rate is positive. -/
  rate_pos : 0 < η
  /-- The rate is at most one half. -/
  rate_le : η ≤ 1 / 2

/-- Membership in a star, for rewriting. -/
@[simp] lemma mem_star {i : Fin k} {x : ι} {e : Fin k → ι} : e ∈ star i x ↔ e i = x := by
  simp [star]

/-- Membership in a neighbourhood, for rewriting. -/
@[simp] lemma mem_touch {e g : Fin k → ι} : g ∈ touch e ↔ ∃ i, g i = e i := by
  simp [touch]

/-- Summing the degrees over one vertex class counts each edge once. -/
lemma sum_star (f : (Fin k → ι) → ℝ) (i : Fin k) : ∑ x, ∑ e ∈ star i x, f e = ∑ e, f e := by
  simp only [star]
  exact Finset.sum_fiberwise _ _ _

namespace RoundInput

variable {w : (Fin k → ι) → ℝ} {η : ℝ}

/-- Every factor of `quiet` is positive, so the rescaling divides by nonzero numbers. -/
lemma factor_pos (h : RoundInput w η) (e : Fin k → ι) : 0 < 1 - η * w e := by
  nlinarith [h.nonneg e, h.le_one e, h.rate_pos, h.rate_le,
    mul_le_mul_of_nonneg_left (h.le_one e) h.rate_pos.le]

/-- Every factor of `quiet` is at most one. -/
lemma factor_le_one (h : RoundInput w η) (e : Fin k → ι) : 1 - η * w e ≤ 1 := by
  linarith [mul_nonneg h.rate_pos.le (h.nonneg e)]

/-- Activation probabilities are at most one. -/
lemma rate_mul_le_one (h : RoundInput w η) (e : Fin k → ι) : η * w e ≤ 1 := by
  linarith [h.factor_pos e]

/-- Division by a survival probability is legitimate. -/
lemma quiet_pos (h : RoundInput w η) (S : Finset (Fin k → ι)) : 0 < quiet w η S :=
  Finset.prod_pos fun a _ => h.factor_pos a

/-- Survival probabilities are at most one. -/
lemma quiet_le_one (h : RoundInput w η) (S : Finset (Fin k → ι)) : quiet w η S ≤ 1 :=
  Finset.prod_le_one₀ (fun a _ => (h.factor_pos a).le) fun a _ => h.factor_le_one a

/-- The union bound for activations in `S`. -/
lemma le_quiet (h : RoundInput w η) (S : Finset (Fin k → ι)) :
    1 - η * ∑ e ∈ S, w e ≤ quiet w η S := by
  rw [Finset.mul_sum]
  exact one_sub_sum_le_prod S (fun a _ => mul_nonneg h.rate_pos.le (h.nonneg a))
    fun a _ => h.rate_mul_le_one a

/-- A vertex survives with probability at least `1 - η`. -/
lemma le_quiet_star (h : RoundInput w η) (i : Fin k) (x : ι) :
    1 - η ≤ quiet w η (star i x) := by
  have := h.le_quiet (star i x)
  nlinarith [mul_le_mul_of_nonneg_left (h.degree i x) h.rate_pos.le]

/-- An edge survives with probability at least `(1 - η) ^ k`, which bounds the rescaling. -/
lemma le_quiet_touch (h : RoundInput w η) (e : Fin k → ι) :
    (1 - η) ^ k ≤ quiet w η (touch e) := by
  have h1 : (1 - η) ^ k ≤ ∏ i : Fin k, quiet w η (star i (e i)) := by
    have := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin k)))
      (f := fun _ => 1 - η) (g := fun i => quiet w η (star i (e i)))
      (fun _ _ => by linarith [h.rate_le]) fun i _ => h.le_quiet_star i (e i)
    simpa using this
  exact h1.trans (prod_prod_le_prod_biUnion h.factor_pos h.factor_le_one _ _)

/-- Fewer forbidden activations give a larger survival probability. -/
lemma quiet_anti (h : RoundInput w η) {S U : Finset (Fin k → ι)} (hSU : S ⊆ U) :
    quiet w η U ≤ quiet w η S := by
  have : quiet w η U = quiet w η (U \ S) * quiet w η S := (Finset.prod_sdiff hSU).symm
  rw [this]
  exact mul_le_of_le_one_left (h.quiet_pos S).le (h.quiet_le_one _)

/-- New weights stay nonnegative. -/
lemma nextWeight_nonneg (h : RoundInput w η) (A : Finset (Fin k → ι)) (e : Fin k → ι) :
    0 ≤ nextWeight w η A e := by
  unfold nextWeight
  split_ifs
  · exact div_nonneg (mul_nonneg (h.nonneg e) (by linarith [h.rate_le])) (h.quiet_pos _).le
  · exact le_rfl

/-- The rescaling is chosen so that the mean weight falls by exactly the factor `1 - η`. -/
lemma mean_nextWeight (h : RoundInput w η) (e : Fin k → ι) :
    ∑ A, bern (fun a => η * w a) A * nextWeight w η A e = (1 - η) * w e := by
  have h1 := sum_bern_disjoint (fun a => η * w a) (touch e)
  have h2 : ∀ A, bern (fun a => η * w a) A * nextWeight w η A e =
      (bern (fun a => η * w a) A * if Disjoint A (touch e) then 1 else 0) *
        (w e * (1 - η) / quiet w η (touch e)) := by
    intro A
    unfold nextWeight
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun A _ => h2 A, ← Finset.sum_mul, h1]
  have := (h.quiet_pos (touch e)).ne'
  change quiet w η (touch e) * _ = _
  field_simp

/-- One round multiplies a weight, hence a codegree, by at most `(1 - η)⁻¹ ^ k`. -/
lemma nextWeight_le (h : RoundInput w η) (A : Finset (Fin k → ι)) (e : Fin k → ι) :
    nextWeight w η A e ≤ w e * (1 - η)⁻¹ ^ k := by
  have hp : 0 < 1 - η := by linarith [h.rate_le]
  have hw := h.nonneg e
  unfold nextWeight
  split_ifs
  · rw [div_eq_mul_inv, inv_pow]
    have h1 : (quiet w η (touch e))⁻¹ ≤ ((1 - η) ^ k)⁻¹ :=
      inv_anti₀ (pow_pos hp k) (h.le_quiet_touch e)
    have h2 : w e * (1 - η) ≤ w e := by nlinarith [h.rate_pos]
    exact mul_le_mul h2 h1 (inv_nonneg.2 (h.quiet_pos _).le) hw
  · positivity

/-- An upper bound for the mean of the conditional covariance of two new weights at a common vertex,
given whether that vertex survives. The bound uses the probability that some active edge touches
both and misses the vertex. Small codegrees make this probability small when the two edges have no
other common vertex (`one_sub_quiet_le`), but not in general. -/
lemma pair_moment (h : RoundInput w η) {i : Fin k} {x : ι} {e f : Fin k → ι}
    (he : e i = x) (hf : f i = x) :
    ∑ A, bern (fun a => η * w a) A *
      ((nextWeight w η A e - (1 - η) / quiet w η (star i x) * w e *
          (if Disjoint A (star i x) then 1 else 0)) *
        (nextWeight w η A f - (1 - η) / quiet w η (star i x) * w f *
          (if Disjoint A (star i x) then 1 else 0))) ≤
      w e * w f * (2 ^ k * (1 - quiet w η ((touch e ∩ touch f) \ star i x))) := by
  set b := bern (fun a => η * w a) with hb
  set pv := quiet w η (star i x) with hpv
  set pe := quiet w η (touch e) with hpe
  set pf := quiet w η (touch f) with hpf
  set pu := quiet w η (touch e ∪ touch f) with hpu
  set g := quiet w η ((touch e ∩ touch f) \ star i x) with hg
  have hse : star i x ⊆ touch e := fun a ha => mem_touch.2 ⟨i, by rw [mem_star.1 ha, he]⟩
  have hsf : star i x ⊆ touch f := fun a ha => mem_touch.2 ⟨i, by rw [mem_star.1 ha, hf]⟩
  have hprod : pu * (g * pv) = pe * pf := by
    have h1 : g * pv = quiet w η (touch e ∩ touch f) :=
      Finset.prod_sdiff (Finset.subset_inter hse hsf)
    rw [h1]
    exact Finset.prod_union_inter
  have hterm : ∀ A, b A *
      ((nextWeight w η A e - (1 - η) / pv * w e * (if Disjoint A (star i x) then 1 else 0)) *
        (nextWeight w η A f - (1 - η) / pv * w f * (if Disjoint A (star i x) then 1 else 0))) =
      (b A * if Disjoint A (touch e ∪ touch f) then 1 else 0) *
          (w e * (1 - η) / pe * (w f * (1 - η) / pf)) -
        (b A * if Disjoint A (touch e) then 1 else 0) *
          (w e * (1 - η) / pe * ((1 - η) / pv * w f)) -
        (b A * if Disjoint A (touch f) then 1 else 0) *
          (w f * (1 - η) / pf * ((1 - η) / pv * w e)) +
        (b A * if Disjoint A (star i x) then 1 else 0) *
          ((1 - η) / pv * w e * ((1 - η) / pv * w f)) := by
    intro A
    have h1 : Disjoint A (touch e) → Disjoint A (star i x) := fun H => H.mono_right hse
    have h2 : Disjoint A (touch f) → Disjoint A (star i x) := fun H => H.mono_right hsf
    unfold nextWeight
    simp only [Finset.disjoint_union_right]
    by_cases ha : Disjoint A (touch e) <;> by_cases hb' : Disjoint A (touch f) <;>
      by_cases hc : Disjoint A (star i x) <;>
      first
        | exact absurd (h1 ha) hc
        | exact absurd (h2 hb') hc
        | (simp only [ha, hb', hc, and_true, and_false, ite_true, ite_false]
           ring)
  rw [Finset.sum_congr rfl fun A _ => hterm A, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hb, sum_bern_disjoint, sum_bern_disjoint, sum_bern_disjoint,
    sum_bern_disjoint]
  change pu * _ - pe * _ - pf * _ + pv * _ ≤ _
  have p1 : 0 < pv := h.quiet_pos _
  have p2 : 0 < pe := h.quiet_pos _
  have p3 : 0 < pf := h.quiet_pos _
  have p4 : 0 < g := h.quiet_pos _
  have hp : 0 < 1 - η := by linarith [h.rate_le]
  have hpv1 : 1 - η ≤ pv := h.le_quiet_star i x
  have hg1 : g ≤ 1 := h.quiet_le_one _
  have hgk : 1 ≤ 2 ^ k * g := by
    have h1 : (1 / 2 : ℝ) ^ k ≤ g := by
      refine le_trans ?_ ((h.le_quiet_touch e).trans (h.quiet_anti ?_))
      · exact pow_le_pow_left₀ (by norm_num) (by linarith [h.rate_le]) k
      · exact Finset.sdiff_subset.trans Finset.inter_subset_left
    calc (1 : ℝ) = 2 ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 2 ^ k * g := by gcongr
  have hpu' : pu = pe * pf / (g * pv) := by
    rw [eq_div_iff (mul_pos p4 p1).ne', hprod]
  have hval : pu * (w e * (1 - η) / pe * (w f * (1 - η) / pf)) -
      pe * (w e * (1 - η) / pe * ((1 - η) / pv * w f)) -
      pf * (w f * (1 - η) / pf * ((1 - η) / pv * w e)) +
      pv * ((1 - η) / pv * w e * ((1 - η) / pv * w f)) =
      w e * w f * ((1 - η) * ((1 - η) / pv) * ((1 - g) * g⁻¹)) := by
    rw [hpu']
    field_simp
    ring
  rw [hval]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.nonneg e) (h.nonneg f))
  have h1 : (1 - η) * ((1 - η) / pv) ≤ 1 := by
    have : (1 - η) / pv ≤ 1 := (div_le_one p1).2 hpv1
    have h0 : 0 ≤ (1 - η) / pv := by positivity
    nlinarith [h.rate_pos]
  have h2 : g⁻¹ ≤ 2 ^ k := by
    rw [inv_le_iff_one_le_mul₀ p4]
    exact hgk
  have h3 : 0 ≤ (1 - g) * g⁻¹ := mul_nonneg (by linarith) (inv_nonneg.2 p4.le)
  calc (1 - η) * ((1 - η) / pv) * ((1 - g) * g⁻¹) ≤ 1 * ((1 - g) * g⁻¹) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ = g⁻¹ * (1 - g) := by ring
    _ ≤ 2 ^ k * (1 - g) := mul_le_mul_of_nonneg_right h2 (by linarith)

end RoundInput

end SharpLossBarrierAveragingAnyFixedNumberJointly
