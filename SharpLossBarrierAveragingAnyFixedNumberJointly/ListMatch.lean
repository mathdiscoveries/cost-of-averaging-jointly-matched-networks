/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.ListsTrim
public import Mathlib.LinearAlgebra.Matrix.Defs
import SharpLossBarrierAveragingAnyFixedNumberJointly.Nibble
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matched lists and their second moments

For lists of vectors of length `√d`, the rounding theorem gives a law on complete matchings whose
mean second moment is close to the one of the trimmed weights. This is the conditional step (9) of
Section 3 of the written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

variable {k m d : ℕ}

/-- The empirical second moment matrix of the stacked tuples of a complete matching `σ` of the lists
`y`, normalized by the length `m` of the lists. -/
def matchMat (σ : Fin k → Equiv.Perm (Fin m)) (y : Fin k → Fin m → Fin d → ℝ) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  Matrix.of fun u v => (∑ x, y u.1 (σ u.1 x) u.2 * y v.1 (σ v.1 x) v.2) / m

/-- The second moment matrix of the stacked tuples with the weights `T`. -/
def weightMat (T : (Fin k → Fin m) → ℝ) (y : Fin k → Fin m → Fin d → ℝ) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  Matrix.of fun u v => (∑ e, T e * (y u.1 (e u.1) u.2 * y v.1 (e v.1) v.2)) / m

theorem abs_coord_mul_le {a b : Fin d → ℝ} (ha : ∑ s, a s ^ 2 = d) (hb : ∑ s, b s ^ 2 = d)
    (s t : Fin d) : |a s * b t| ≤ d := by
  have h1 : a s ^ 2 ≤ d := by
    rw [← ha]
    exact Finset.single_le_sum (f := fun s => a s ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
  have h2 : b t ^ 2 ≤ d := by
    rw [← hb]
    exact Finset.single_le_sum (f := fun s => b s ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ t)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a s + b t), sq_nonneg (a s - b t)]

theorem abs_matchMat_le (hm : 1 ≤ m) (σ : Fin k → Equiv.Perm (Fin m))
    {y : Fin k → Fin m → Fin d → ℝ} (hy : ∀ i x, ∑ s, y i x s ^ 2 = d) (u v : Fin k × Fin d) :
    |matchMat σ y u v| ≤ d := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [matchMat, Matrix.of_apply, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => abs_coord_mul_le (hy _ _) (hy _ _) _ _).trans (le_of_eq ?_)
  simp; ring

theorem abs_weightMat_le (hm : 1 ≤ m) {T : (Fin k → Fin m) → ℝ} (hT : ∀ e, 0 ≤ T e)
    (hTm : ∑ e, T e ≤ m) {y : Fin k → Fin m → Fin d → ℝ} (hy : ∀ i x, ∑ s, y i x s ^ 2 = d)
    (u v : Fin k × Fin d) : |weightMat T y u v| ≤ d := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [weightMat, Matrix.of_apply, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ e, |T e * (y u.1 (e u.1) u.2 * y v.1 (e v.1) v.2)| ≤ T e * d := fun e => by
    rw [abs_mul, abs_of_nonneg (hT e)]
    exact mul_le_mul_of_nonneg_left (abs_coord_mul_le (hy _ _) (hy _ _) _ _) (hT e)
  refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hTm (Nat.cast_nonneg d)

/-- The total weight is the sum of the degrees in the first list. -/
theorem sum_le_card (hk : 1 ≤ k) {T : (Fin k → Fin m) → ℝ}
    (hdeg : ∀ i x, ∑ e with e i = x, T e ≤ 1) : ∑ e, T e ≤ m := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun e : Fin k → Fin m => e ⟨0, hk⟩) (fun _ _ => Finset.mem_univ _)]
  refine (Finset.sum_le_sum fun x _ => hdeg _ x).trans (le_of_eq ?_)
  simp

/-- A sum over the tuples of a matching as a sum over all edges. -/
theorem sum_matching_eq (hk : 1 ≤ k) (σ : Fin k → Equiv.Perm (Fin m))
    (f : (Fin k → Fin m) → ℝ) :
    ∑ x, f (fun i => σ i x) = ∑ e, if ∃ x, ∀ i, σ i x = e i then f e else 0 := by
  have hinj : Function.Injective fun (x : Fin m) (i : Fin k) => σ i x := fun x x' h =>
    (σ ⟨0, hk⟩).injective (congrFun h ⟨0, hk⟩)
  rw [← Finset.sum_filter, ← Finset.sum_image (s := Finset.univ) (g := fun x i => σ i x) (f := f)
    fun x _ x' _ h => hinj h]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp [funext_iff]

/-- The rounding theorem of Section 2 applied to trimmed weights on given lists. -/
theorem exists_matching_law (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∀ (m d : ℕ), 1 ≤ m →
    ∀ (T : (Fin k → Fin m) → ℝ) (δ η : ℝ) (R : ℕ), (∀ e, 0 ≤ T e) →
    (∀ i x, ∑ e with e i = x, T e ≤ 1) →
    (∀ i l x y, i ≠ l → ∑ e with e i = x ∧ e l = y, T e ≤ δ) →
    0 ≤ δ → 0 < η → η ≤ 1 / 2 → δ * ((1 - η)⁻¹) ^ (k * R) ≤ 1 →
    ∀ y : Fin k → Fin m → Fin d → ℝ, (∀ i x, ∑ s, y i x s ^ 2 = d) →
    ∃ μ : (Fin k → Equiv.Perm (Fin m)) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      ∀ u v, |∑ σ, μ σ * matchMat σ y u v - weightMat T y u v| ≤
        d * ((m - ∑ e, T e) / m +
          C * (η + (1 - η) ^ R + Real.sqrt (δ * ((1 - η)⁻¹) ^ (k * R)) / η)) := by
  classical
  obtain ⟨C, hC, hround⟩ := exists_rounding k hk
  refine ⟨C, hC, fun m d hm T δ η R hT hdeg hcod hδ hη hη2 hδR y hy => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := hround (Fin m) T δ η R hT hdeg hcod hδ hη hη2 hδR
  refine ⟨μ, hμ0, hμ1, fun u v => ?_⟩
  rw [Fintype.card_fin] at hμ
  have hμ' : ∑ e, |(∑ σ, if ∃ x, ∀ i, σ i x = e i then μ σ else 0) - T e| ≤
      (m - ∑ e, T e) + C * m *
        (η + (1 - η) ^ R + Real.sqrt (δ * ((1 - η)⁻¹) ^ (k * R)) / η) := by
    convert hμ
  let f : (Fin k → Fin m) → ℝ := fun e => y u.1 (e u.1) u.2 * y v.1 (e v.1) v.2
  have hf : ∀ e, |f e| ≤ d := fun e => abs_coord_mul_le (hy _ _) (hy _ _) _ _
  have h1 : ∑ σ, μ σ * matchMat σ y u v =
      (∑ e, (∑ σ, if ∃ x, ∀ i, σ i x = e i then μ σ else 0) * f e) / m := by
    have h2 : ∀ σ : Fin k → Equiv.Perm (Fin m), matchMat σ y u v =
        (∑ e, if ∃ x, ∀ i, σ i x = e i then f e else 0) / m := by
      intro σ
      rw [← sum_matching_eq (by omega) σ f]
      rfl
    simp only [h2, Finset.sum_mul, mul_div_assoc']
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
  have h3 : ∑ σ, μ σ * matchMat σ y u v - weightMat T y u v =
      (∑ e, ((∑ σ, if ∃ x, ∀ i, σ i x = e i then μ σ else 0) - T e) * f e) / m := by
    rw [h1, weightMat, Matrix.of_apply, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [h3, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∀ e, |((∑ σ, if ∃ x, ∀ i, σ i x = e i then μ σ else 0) - T e) * f e| ≤
      |(∑ σ, if ∃ x, ∀ i, σ i x = e i then μ σ else 0) - T e| * d := fun e => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf e) (abs_nonneg _)
  refine (Finset.sum_le_sum fun e _ => h4 e).trans ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hμ' (Nat.cast_nonneg d)).trans (le_of_eq ?_)
  field_simp

end SharpLossBarrierAveragingAnyFixedNumberJointly
