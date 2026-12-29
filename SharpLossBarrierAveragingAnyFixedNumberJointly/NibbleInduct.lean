/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.NibbleExcess
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating the round

A random matching is recorded only through its vector of edge probabilities, a point of the convex
hull of matching indicators. One round turns points that nearly cover each possible remaining
weight into a point that nearly covers the original weight. Induction on the number of rounds gives
the cover, with an error that is a multiple of the total weight.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Edges of `M` are pairwise vertex-disjoint. -/
def IsMatching (M : Finset (Fin k → ι)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ i, e i ≠ f i

/-- The indicator vector of a set of edges. -/
def edgeVec (M : Finset (Fin k → ι)) (e : Fin k → ι) : ℝ := if e ∈ M then 1 else 0

/-- The edge probability vectors of random matchings inside the support of `w`. -/
def matchHull (w : (Fin k → ι) → ℝ) : Set ((Fin k → ι) → ℝ) :=
  convexHull ℝ {q | ∃ M : Finset (Fin k → ι), (∀ e ∈ M, 0 < w e) ∧ IsMatching M ∧ q = edgeVec M}

/-- The active edges of positive weight that no other active edge touches. -/
def accepted (w : (Fin k → ι) → ℝ) (A : Finset (Fin k → ι)) : Finset (Fin k → ι) :=
  A.filter fun e => 0 < w e ∧ Disjoint A ((touch e).erase e)

omit [Fintype ι] in
/-- Coordinates of an indicator vector are nonnegative. -/
lemma edgeVec_nonneg (M : Finset (Fin k → ι)) (e : Fin k → ι) : 0 ≤ edgeVec M e := by
  unfold edgeVec
  split_ifs <;> simp

/-- Accepted edges avoid every surviving edge, so a matching of the survivors can be added. -/
lemma accepted_add_mem (hk : 0 < k) {w : (Fin k → ι) → ℝ} {η : ℝ} (h : RoundInput w η)
    (A : Finset (Fin k → ι)) {q : (Fin k → ι) → ℝ} (hq : q ∈ matchHull (trimmed w η A)) :
    edgeVec (accepted w A) + q ∈ matchHull w := by
  have hsub : matchHull (trimmed w η A) ⊆
      (fun z => edgeVec (accepted w A) + z) ⁻¹' matchHull w := by
    refine convexHull_min ?_ ((convex_convexHull ℝ _).translate_preimage_right _)
    rintro _ ⟨M, hMw, hM, rfl⟩
    have hsurv : ∀ e ∈ M, 0 < w e ∧ Disjoint A (touch e) := by
      intro e he
      have h1 : 0 < nextWeight w η A e := (hMw e he).trans_le (h.trimmed_le A e)
      unfold nextWeight at h1
      split_ifs at h1 with hd
      · refine ⟨(h.nonneg e).lt_of_ne ?_, hd⟩
        intro h0
        rw [← h0] at h1
        simp at h1
      · exact absurd h1 (lt_irrefl _)
    have hcross : ∀ e ∈ accepted w A, ∀ f ∈ M, ∀ i, e i ≠ f i := by
      intro e he f hf i hef
      exact Finset.disjoint_left.1 (hsurv f hf).2 (Finset.mem_filter.1 he).1
        (mem_touch.2 ⟨i, hef⟩)
    refine subset_convexHull ℝ _ ⟨accepted w A ∪ M, ?_, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_union.1 he with he | he
      · exact (Finset.mem_filter.1 he).2.1
      · exact (hsurv e he).1
    · intro e he f hf hef i hi
      rcases Finset.mem_union.1 he with he | he <;> rcases Finset.mem_union.1 hf with hf | hf
      · exact Finset.disjoint_left.1 (Finset.mem_filter.1 he).2.2 (Finset.mem_filter.1 hf).1
          (Finset.mem_erase.2 ⟨hef.symm, mem_touch.2 ⟨i, hi.symm⟩⟩)
      · exact hcross e he f hf i hi
      · exact hcross f hf e he i hi.symm
      · exact hM e he f hf hef i hi
    · funext e
      have : ¬(e ∈ accepted w A ∧ e ∈ M) := fun H => hcross e H.1 e H.2 ⟨0, hk⟩ rfl
      simp only [Pi.add_apply, edgeVec, Finset.mem_union]
      by_cases h1 : e ∈ accepted w A <;> by_cases h2 : e ∈ M <;> simp_all
  exact hsub hq

/-- Accepted edges carry nearly the share `η` of the weight. -/
lemma RoundInput.mean_accepted {w : (Fin k → ι) → ℝ} {η : ℝ} (h : RoundInput w η)
    (e : Fin k → ι) :
    η * w e * (1 - k * η) ≤ ∑ A, bern (fun a => η * w a) A * edgeVec (accepted w A) e := by
  rcases (h.nonneg e).eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [mul_zero, zero_mul]
    exact Finset.sum_nonneg fun A _ => mul_nonneg
      (bern_nonneg (fun a => mul_nonneg h.rate_pos.le (h.nonneg a)) h.rate_mul_le_one A)
      (edgeVec_nonneg _ _)
  · refine (h.mean_accept e).trans_eq (Finset.sum_congr rfl fun A _ => ?_)
    simp [edgeVec, accepted, h0]

/-- One round of the induction: covers of all possible remainders give a cover of `w`. -/
lemma cover_step (hk : 0 < k) {w : (Fin k → ι) → ℝ} {η δ s a : ℝ} (h : RoundInput w η)
    (hδ : 0 ≤ δ) (hc : CodegreeLe w δ) (hs : 0 < s) (hs1 : s ≤ 1) (hδs : δ ≤ s ^ 2) (ha : 0 ≤ a)
    (H : ∀ A, ∃ q ∈ matchHull (trimmed w η A),
      ∑ e, max (trimmed w η A e - q e) 0 ≤ a * ∑ e, trimmed w η A e) :
    ∃ q ∈ matchHull w, ∑ e, max (w e - q e) 0 ≤
      (k * η ^ 2 + k * (momentConst k + 1) * s + (1 - η) * a) * ∑ e, w e := by
  choose q hq hqd using H
  set b := bern (fun a => η * w a) with hb
  have hb0 : ∀ A, 0 ≤ b A := fun A =>
    bern_nonneg (fun a => mul_nonneg h.rate_pos.le (h.nonneg a)) h.rate_mul_le_one A
  have hb1 : ∑ A, b A = 1 := sum_bern _
  refine ⟨∑ A, b A • (edgeVec (accepted w A) + q A),
    (convex_convexHull ℝ _).sum_mem (fun A _ => hb0 A) hb1
      fun A _ => accepted_add_mem hk h A (hq A), ?_⟩
  have hpt : ∀ e, max (w e - (∑ A, b A • (edgeVec (accepted w A) + q A)) e) 0 ≤
      k * η ^ 2 * w e + ∑ A, b A * ((nextWeight w η A e - trimmed w η A e) +
        max (trimmed w η A e - q A e) 0) := by
    intro e
    have h1 := h.mean_accepted e
    have h2 := h.mean_nextWeight e
    rw [← hb] at h1 h2
    have h3 : (∑ A, b A • (edgeVec (accepted w A) + q A)) e =
        ∑ A, b A * edgeVec (accepted w A) e + ∑ A, b A * q A e := by
      simp [Finset.sum_apply, Finset.sum_add_distrib]
    have h4 : ∑ A, b A * nextWeight w η A e - ∑ A, b A * q A e ≤
        ∑ A, b A * ((nextWeight w η A e - trimmed w η A e) +
          max (trimmed w η A e - q A e) 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun A _ => ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hb0 A)
      linarith [le_max_left (trimmed w η A e - q A e) 0]
    refine max_le ?_ ?_
    · rw [h3]
      linarith
    · refine add_nonneg (mul_nonneg (by positivity) (h.nonneg e))
        (Finset.sum_nonneg fun A _ => mul_nonneg (hb0 A) (add_nonneg ?_ (le_max_right _ _)))
      exact sub_nonneg.2 (h.trimmed_le A e)
  have hloss := h.mean_trimmed_loss hδ hc hs hs1 hδs
  rw [← hb] at hloss
  have hrest : ∑ A, b A * ∑ e, max (trimmed w η A e - q A e) 0 ≤ (1 - η) * a * ∑ e, w e := by
    calc ∑ A, b A * ∑ e, max (trimmed w η A e - q A e) 0
        ≤ ∑ A, b A * (a * ∑ e, nextWeight w η A e) := by
          refine Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ((hqd A).trans ?_) (hb0 A)
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun e _ => h.trimmed_le A e) ha
      _ = a * ∑ e, ∑ A, b A * nextWeight w η A e := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ = (1 - η) * a * ∑ e, w e := by
          rw [Finset.sum_congr rfl fun e _ => h.mean_nextWeight e, ← Finset.mul_sum]
          ring
  calc ∑ e, max (w e - (∑ A, b A • (edgeVec (accepted w A) + q A)) e) 0
      ≤ ∑ e, (k * η ^ 2 * w e + ∑ A, b A * ((nextWeight w η A e - trimmed w η A e) +
          max (trimmed w η A e - q A e) 0)) := Finset.sum_le_sum fun e _ => hpt e
    _ = k * η ^ 2 * ∑ e, w e + (∑ A, b A * ∑ e, (nextWeight w η A e - trimmed w η A e) +
          ∑ A, b A * ∑ e, max (trimmed w η A e - q A e) 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    _ ≤ (k * η ^ 2 + k * (momentConst k + 1) * s + (1 - η) * a) * ∑ e, w e := by linarith

/-- The cover after `R` rounds. The error solves the recursion
`a (t + 1) = k η² + c s + (1 - η) a t` with `a 0 = 1`. -/
theorem exists_cover (hk : 0 < k) {η s : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hs : 0 < s)
    (hs1 : s ≤ 1) (R : ℕ) : ∀ (w : (Fin k → ι) → ℝ) (δ : ℝ), (∀ e, 0 ≤ w e) →
      (∀ i x, ∑ e ∈ star i x, w e ≤ 1) → 0 ≤ δ → CodegreeLe w δ →
      δ * (1 - η)⁻¹ ^ (k * R) ≤ s ^ 2 →
      ∃ q ∈ matchHull w, ∑ e, max (w e - q e) 0 ≤
        ((1 - η) ^ R + k * η + k * (momentConst k + 1) * s / η) * ∑ e, w e := by
  have hc0 := momentConst_nonneg k
  have hp : 0 < 1 - η := by linarith
  have hpinv : 1 ≤ (1 - η)⁻¹ := (one_le_inv₀ hp).2 (by linarith)
  induction R with
  | zero =>
    intro w δ hw _ _ _ _
    refine ⟨edgeVec ∅, subset_convexHull ℝ _ ⟨∅, by simp, by simp [IsMatching], rfl⟩, ?_⟩
    have h1 : ∑ e, max (w e - edgeVec ∅ e) 0 = ∑ e, w e :=
      Finset.sum_congr rfl fun e _ => by simp [edgeVec, hw e]
    rw [h1]
    refine le_mul_of_one_le_left (Finset.sum_nonneg fun e _ => hw e) ?_
    have : 0 ≤ k * η + k * (momentConst k + 1) * s / η := by positivity
    rw [pow_zero]
    linarith
  | succ R ih =>
    intro w δ hw hdeg hδ hcod hsmall
    have h : RoundInput w η :=
      { nonneg := hw
        le_one := fun e => (Finset.single_le_sum (fun a _ => hw a)
          (mem_star.2 (rfl : e ⟨0, hk⟩ = e ⟨0, hk⟩))).trans (hdeg _ _)
        degree := hdeg
        rate_pos := hη
        rate_le := hη2 }
    have hδs : δ ≤ s ^ 2 :=
      (le_mul_of_one_le_right hδ (one_le_pow₀ hpinv)).trans hsmall
    have ha : 0 ≤ (1 - η) ^ R + k * η + k * (momentConst k + 1) * s / η := by positivity
    obtain ⟨q, hq, hqd⟩ := cover_step hk h hδ hcod hs hs1 hδs ha fun A => by
      refine ih (trimmed w η A) (δ * (1 - η)⁻¹ ^ k) (h.trimmed_nonneg A) (h.trimmed_degree A)
        (by positivity) ?_ ?_
      · intro i l x y hil
        calc ∑ e with e i = x ∧ e l = y, trimmed w η A e
            ≤ ∑ e with e i = x ∧ e l = y, w e * (1 - η)⁻¹ ^ k :=
              Finset.sum_le_sum fun e _ => (h.trimmed_le A e).trans (h.nextWeight_le A e)
          _ ≤ δ * (1 - η)⁻¹ ^ k := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (hcod i l x y hil) (by positivity)
      · rwa [mul_assoc, ← pow_add, show k + k * R = k * (R + 1) by ring]
    refine ⟨q, hq, hqd.trans_eq ?_⟩
    congr 1
    field_simp
    ring

end SharpLossBarrierAveragingAnyFixedNumberJointly
