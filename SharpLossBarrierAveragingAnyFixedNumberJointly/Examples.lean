/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two examples from the written proof

`parity_weights` is the example at the start of the written proof: unit vertex sums do not make an
array of weights a mixture of complete matchings, which is why Section 2 needs small codegrees.
`diagonal_violates_prefix_bound` is the example at the end of Section 5: the bound (13) on the
eigenvalues needs the identity diagonal blocks, because a positive diagonal matrix with the right
trace can violate it. No other theorem uses these two.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

/-- On three lists labeled `0, 1`, the weight `1/2` on the triples of even parity and zero on the
others. -/
def parityWeight (e : Fin 3 → Fin 2) : ℝ :=
  if (e 0 + e 1 + e 2 : Fin 2) = 0 then 1 / 2 else 0

/-- The even-parity weights have weight one at every vertex, but they are not a mixture of complete
matchings: a complete matching of the three lists has the two triples `x ↦ (σ_0 x, σ_1 x, σ_2 x)`,
and one of the two always has odd parity. -/
theorem parity_weights :
    (∀ (i : Fin 3) (x : Fin 2), ∑ e with e i = x, parityWeight e = 1) ∧
    ¬ ∃ μ : (Fin 3 → Equiv.Perm (Fin 2)) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      ∀ e, parityWeight e = ∑ σ, μ σ * (Finset.univ.filter fun x => ∀ i, σ i x = e i).card := by
  constructor
  · intro i x
    have h : (Finset.univ.filter fun e : Fin 3 → Fin 2 =>
        e i = x ∧ (e 0 + e 1 + e 2 : Fin 2) = 0).card = 2 := by
      revert i x
      decide
    simp only [parityWeight]
    rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, h]
    norm_num
  · rintro ⟨μ, h0, h1, h⟩
    obtain ⟨σ, -, hσ⟩ : ∃ σ ∈ Finset.univ, 0 < μ σ := by
      refine Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) ?_
      rw [h1, Finset.sum_const_zero]
      exact one_pos
    have hodd : ∃ x, ((σ 0 x + σ 1 x + σ 2 x : Fin 2)) ≠ 0 := by
      clear hσ h h0 h1
      revert σ
      decide
    obtain ⟨x, hx⟩ := hodd
    have h2 := h fun i => σ i x
    rw [parityWeight, ite_eq_right hx] at h2
    have h3 : 0 < μ σ * (Finset.univ.filter fun y => ∀ i, σ i y = σ i x).card := by
      refine mul_pos hσ (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, ?_⟩))
      simp
    have h4 := Finset.single_le_sum (f := fun τ : Fin 3 → Equiv.Perm (Fin 2) =>
      μ τ * ((Finset.univ.filter fun y => ∀ i, τ i y = σ i x).card : ℝ))
      (fun τ _ => mul_nonneg (h0 τ) (Nat.cast_nonneg _)) (Finset.mem_univ σ)
    linarith

/-- A positive definite diagonal matrix of trace two, for `k = d = 2`, whose smallest eigenvalue
`0.25` is more than one minus its largest eigenvalue `0.9`. This is the failure of (13) at
`t = 1`. -/
theorem diagonal_violates_prefix_bound :
    (Matrix.diagonal ![(0.9 : ℝ), 0.6, 0.25, 0.25]).PosDef ∧
    (Matrix.diagonal ![(0.9 : ℝ), 0.6, 0.25, 0.25]).trace = 2 ∧
    (∀ i, ![(0.9 : ℝ), 0.6, 0.25, 0.25] i ≤ 0.9) ∧
    (∀ i, 0.25 ≤ ![(0.9 : ℝ), 0.6, 0.25, 0.25] i) ∧ ¬ (0.25 : ℝ) ≤ 1 - 0.9 := by
  refine ⟨Matrix.PosDef.diagonal fun i => ?_, ?_, fun i => ?_, fun i => ?_, by norm_num⟩
  · fin_cases i <;> norm_num
  · rw [Matrix.trace_diagonal, Fin.sum_univ_four]
    norm_num
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num

end SharpLossBarrierAveragingAnyFixedNumberJointly
