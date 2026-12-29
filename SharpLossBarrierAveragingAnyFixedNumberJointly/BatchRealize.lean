/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.BatchPerm
import SharpLossBarrierAveragingAnyFixedNumberJointly.Select
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matchings for given frames

The deterministic part of Section 3 of the written proof. When the averages over the batches of the
trimmed second moments are close to a matrix `G`, one matching can be chosen in every batch and row
position so that the average of the matched second moments is close to `G`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

/-- The choice of the matchings of all batches, from the laws that the rounding theorem gives. The
number `ε₃` bounds the deviation that is left after the choice. -/
theorem exists_batch_matchings (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ {L N m c d : ℕ} (h : N * m ≤ c), 1 ≤ N → 1 ≤ m → 1 ≤ d →
    ∀ (T : (Fin k → Fin m → Fin d → ℝ) → (Fin k → Fin m) → ℝ) (δ η : ℝ) (R : ℕ),
    (∀ y e, 0 ≤ T y e) → (∀ y i x, ∑ e with e i = x, T y e ≤ 1) →
    (∀ y i l x x', i ≠ l → ∑ e with e i = x ∧ e l = x', T y e ≤ δ) →
    0 ≤ δ → 0 < η → η ≤ 1 / 2 → δ * ((1 - η)⁻¹) ^ (k * R) ≤ 1 →
    ∀ (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin L)
      (G : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) (ε₁ ε₂ ε₃ : ℝ), 0 ≤ ε₃ →
    (∀ r u v, |(∑ β : Fin N,
        weightMat (T (batchLists h F j (β, r))) (batchLists h F j (β, r)) u v) / N - G u v| ≤ ε₁) →
    (∀ r : Fin d, (∑ β : Fin N, (m - ∑ e, T (batchLists h F j (β, r)) e) / m) / N ≤ ε₂) →
    (N * d : ℝ) * ((k * d) ^ 2 * (2 * d) ^ 2) ≤ (N * d * ε₃) ^ 2 →
    ∃ σ : Fin N × Fin d → Fin k → Equiv.Perm (Fin m), ∀ u v,
      |(∑ p, matchMat (σ p) (batchLists h F j p) u v) / (N * d) - G u v| ≤
        ε₁ + d * (ε₂ + C * (η + (1 - η) ^ R + Real.sqrt (δ * ((1 - η)⁻¹) ^ (k * R)) / η)) + ε₃ := by
  classical
  obtain ⟨C, hC, hlaw⟩ := exists_matching_law k hk
  refine ⟨C, hC, ?_⟩
  intro L N m c d h hN hm hd T δ η R hT hdeg hcod hδ hη hη2 hδR F j G ε₁ ε₂ ε₃ hε₃ h1 h2 h3
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set err := η + (1 - η) ^ R + Real.sqrt (δ * ((1 - η)⁻¹) ^ (k * R)) / η with herr
  let y : Fin N × Fin d → Fin k → Fin m → Fin d → ℝ := batchLists h F j
  have hy : ∀ p i x, ∑ s, y p i x s ^ 2 = d := batchLists_norm h F j
  choose μ hμ0 hμ1 hμ using fun p => hlaw m d hm (T (y p)) δ η R (hT _) (hdeg _) (hcod _) hδ hη hη2
    hδR (y p) (hy p)
  let X : Fin N × Fin d → (Fin k → Equiv.Perm (Fin m)) →
      ((Fin k × Fin d) × (Fin k × Fin d)) → ℝ := fun p σ q => matchMat σ (y p) q.1 q.2
  have hXb : ∀ p σ q, |X p σ q| ≤ d := fun p σ q => abs_matchMat_le hm σ (hy p) _ _
  have hmeanb : ∀ p q, |∑ τ, μ p τ * X p τ q| ≤ d := by
    intro p q
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ τ, |μ p τ * X p τ q| ≤ ∑ τ, μ p τ * d := Finset.sum_le_sum fun τ _ => by
          rw [abs_mul, abs_of_nonneg (hμ0 p τ)]
          exact mul_le_mul_of_nonneg_left (hXb p τ q) (hμ0 p τ)
      _ = d := by rw [← Finset.sum_mul, hμ1, one_mul]
  obtain ⟨σ, hσ⟩ := exists_selection μ hμ0 hμ1 X (R := 2 * d) (fun p τ q =>
    (abs_sub _ _).trans (by linarith [hXb p τ q, hmeanb p q])) Finset.univ
  refine ⟨σ, fun u v => ?_⟩
  set Dev : ℝ := ∑ p, (X p (σ p) (u, v) - ∑ τ, μ p τ * X p τ (u, v)) with hDev
  have hDevb : |Dev| ≤ N * d * ε₃ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h4 := Finset.single_le_sum (f := fun q =>
      (∑ p, (X p (σ p) q - ∑ τ, μ p τ * X p τ q)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ (u, v))
    refine (h4.trans hσ).trans (le_trans (le_of_eq ?_) h3)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hmean : |∑ p, (∑ τ, μ p τ * X p τ (u, v) - weightMat (T (y p)) (y p) u v)| ≤
      N * d * (d * (ε₂ + C * err)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => hμ p u v).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type,
      Finset.sum_comm]
    have h5 : ∑ r : Fin d, ∑ β : Fin N, (m - ∑ e, T (y (β, r)) e) / m ≤ ∑ _r : Fin d, N * ε₂ := by
      refine Finset.sum_le_sum fun r _ => ?_
      have := h2 r
      rwa [div_le_iff₀ hN0, mul_comm] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    push_cast
    have h6 : (N * d : ℝ) * (d * (ε₂ + C * err)) = d * (d * (N * ε₂) + N * d * (C * err)) := by ring
    rw [h6]
    gcongr
  have hY : |∑ p, (weightMat (T (y p)) (y p) u v - G u v)| ≤ N * d * ε₁ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h7 : ∀ r : Fin d, |∑ β : Fin N, (weightMat (T (y (β, r))) (y (β, r)) u v - G u v)| ≤
        N * ε₁ := by
      intro r
      have h8 : ∑ β : Fin N, (weightMat (T (y (β, r))) (y (β, r)) u v - G u v) =
          N * ((∑ β : Fin N, weightMat (T (y (β, r))) (y (β, r)) u v) / N - G u v) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [h8, abs_mul, abs_of_pos hN0]
      exact mul_le_mul_of_nonneg_left (h1 r u v) hN0.le
    refine (Finset.sum_le_sum fun r _ => h7 r).trans (le_of_eq ?_)
    simp; ring
  have hNd : (0 : ℝ) < N * d := by positivity
  have htotal : (∑ p, matchMat (σ p) (y p) u v) / (N * d) - G u v =
      (Dev + ∑ p, (∑ τ, μ p τ * X p τ (u, v) - weightMat (T (y p)) (y p) u v) +
        ∑ p, (weightMat (T (y p)) (y p) u v - G u v)) / (N * d) := by
    rw [hDev, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, eq_div_iff hNd.ne', sub_mul,
      div_mul_cancel₀ _ hNd.ne']
    have h9 : G u v * (N * d) = ∑ _p : Fin N × Fin d, G u v := by
      simp [Fintype.card_prod]; ring
    rw [h9, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by simp only [X]; ring
  change |(∑ p, matchMat (σ p) (y p) u v) / (N * d) - G u v| ≤ _
  rw [htotal, abs_div, abs_of_pos hNd, div_le_iff₀ hNd]
  refine (abs_add_three _ _ _).trans ?_
  linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
