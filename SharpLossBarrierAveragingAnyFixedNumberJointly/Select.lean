/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing one matching in every batch

Section 3 of the written proof draws a random matching in every batch and lets the batches average
out. Here one matching is chosen in every batch, one after the other, so that the total deviation
from the means stays of the order of the square root of the number of batches.
-/

@[expose] public section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

/-- One value of a random variable is at most its mean. -/
theorem exists_le_mean {Ω₀ : Type} [Fintype Ω₀] (μ : Ω₀ → ℝ) (h0 : ∀ σ, 0 ≤ μ σ)
    (h1 : ∑ σ, μ σ = 1) (f : Ω₀ → ℝ) {C : ℝ} (hf : ∑ σ, μ σ * f σ ≤ C) : ∃ σ, f σ ≤ C := by
  by_contra h
  push Not at h
  have h2 : ∑ σ, μ σ * C < ∑ σ, μ σ * f σ := by
    refine Finset.sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left (h σ).le (h0 σ)) ?_
    by_contra h3
    push Not at h3
    have h4 : ∀ σ, μ σ = 0 := by
      intro σ
      by_contra h5
      have h6 : 0 < μ σ := lt_of_le_of_ne (h0 σ) (Ne.symm h5)
      exact absurd (h3 σ (Finset.mem_univ σ)) (not_le.mpr (mul_lt_mul_of_pos_left (h σ) h6))
    simp [h4] at h1
  rw [← Finset.sum_mul, h1, one_mul] at h2
  linarith

/-- The choice of the matchings, with a bound for the sum of the squared deviations. -/
theorem exists_selection {J Ω₀ U : Type} [Fintype Ω₀] [Fintype U] [DecidableEq J]
    (μ : J → Ω₀ → ℝ) (h0 : ∀ j σ, 0 ≤ μ j σ) (h1 : ∀ j, ∑ σ, μ j σ = 1)
    (X : J → Ω₀ → U → ℝ) {R : ℝ} (hR : ∀ j σ u, |X j σ u - ∑ τ, μ j τ * X j τ u| ≤ R)
    (s : Finset J) : ∃ c : J → Ω₀,
      ∑ u, (∑ j ∈ s, (X j (c j) u - ∑ τ, μ j τ * X j τ u)) ^ 2 ≤
        s.card * (Fintype.card U * R ^ 2) := by
  classical
  have hne : ∀ j, Nonempty Ω₀ := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using h1 j
  induction s using Finset.induction_on with
  | empty => exact ⟨fun j => (hne j).some, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c, hc⟩ := ih
    set Y : U → ℝ := fun u => ∑ i ∈ s, (X i (c i) u - ∑ τ, μ i τ * X i τ u) with hY
    obtain ⟨σ, hσ⟩ := exists_le_mean (μ j) (h0 j) (h1 j)
      (fun σ => ∑ u, Y u * (X j σ u - ∑ τ, μ j τ * X j τ u)) (C := 0) (by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine le_of_eq (Finset.sum_eq_zero fun u _ => ?_)
        have h2 : ∀ σ, μ j σ * (Y u * (X j σ u - ∑ τ, μ j τ * X j τ u)) =
            Y u * (μ j σ * X j σ u) - Y u * (∑ τ, μ j τ * X j τ u) * μ j σ := fun σ => by ring
        simp only [h2]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1 j]
        ring)
    refine ⟨Function.update c j σ, ?_⟩
    have h3 : ∀ u, ∑ i ∈ insert j s, (X i (Function.update c j σ i) u - ∑ τ, μ i τ * X i τ u) =
        (X j σ u - ∑ τ, μ j τ * X j τ u) + Y u := by
      intro u
      rw [Finset.sum_insert hj, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne fun h => hj (by rw [← h]; exact hi)]
    simp only [h3]
    have h4 : ∀ u, ((X j σ u - ∑ τ, μ j τ * X j τ u) + Y u) ^ 2 =
        (X j σ u - ∑ τ, μ j τ * X j τ u) ^ 2 + 2 * (Y u * (X j σ u - ∑ τ, μ j τ * X j τ u)) +
          Y u ^ 2 := fun u => by ring
    simp only [h4, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, Finset.card_insert_of_notMem hj]
    have h5 : ∑ u, (X j σ u - ∑ τ, μ j τ * X j τ u) ^ 2 ≤ Fintype.card U * R ^ 2 := by
      calc _ ≤ ∑ _u : U, R ^ 2 := Finset.sum_le_sum fun u _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hR j σ u) 2
        _ = _ := by simp
    push_cast
    linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
