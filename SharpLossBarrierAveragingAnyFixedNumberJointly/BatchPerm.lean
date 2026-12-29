/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.ListMatch
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Reduction
public import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From matched batches to permutations of the units

The step "From lists to frames" in Section 3 of the written proof. The blocks are divided into
batches of equal size, a few blocks are left over and stay in place, and the matchings of the
batches and row positions are put together to one permutation of the units for each model.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

/-- Block number `x` of batch `β`, when `N` batches of `m` blocks fit into `c` blocks. -/
def batchBlock {N m c : ℕ} (h : N * m ≤ c) (p : Fin N × Fin m) : Fin c :=
  Fin.castLE h (finProdFinEquiv p)

theorem batchBlock_injective {N m c : ℕ} (h : N * m ≤ c) : Function.Injective (batchBlock h) :=
  (Fin.castLE_injective h).comp finProdFinEquiv.injective

section

variable {k L N m c d : ℕ} (h : N * m ≤ c)

/-- The unit in row `r` of block `x` of batch `β`. -/
def batchUnit : (Fin N × Fin d) × Fin m ↪ Fin c × Fin d where
  toFun p := (batchBlock h (p.1.1, p.2), p.1.2)
  inj' := by
    rintro ⟨⟨β, r⟩, x⟩ ⟨⟨β', r'⟩, x'⟩ hp
    simp only [Prod.mk.injEq] at hp
    have h1 := batchBlock_injective h hp.1
    simp only [Prod.mk.injEq] at h1
    rw [h1.1, h1.2, hp.2]

/-- The permutation of the units of model `i` that acts by the chosen matching in every batch and
row position. -/
def batchPerm (σ : Fin N × Fin d → Fin k → Equiv.Perm (Fin m)) (i : Fin k) :
    Equiv.Perm (Fin c × Fin d) :=
  Equiv.Perm.viaEmbedding (Equiv.prodCongrRight fun j => σ j i) (batchUnit h)

theorem batchPerm_batchUnit (σ : Fin N × Fin d → Fin k → Equiv.Perm (Fin m)) (i : Fin k)
    (j : Fin N × Fin d) (x : Fin m) :
    batchPerm h σ i (batchUnit h (j, x)) = batchUnit h (j, σ j i x) := by
  rw [batchPerm, Equiv.Perm.viaEmbedding_apply]
  rfl

theorem batchPerm_of_notMem (σ : Fin N × Fin d → Fin k → Equiv.Perm (Fin m)) (i : Fin k)
    {u : Fin c × Fin d} (hu : u ∉ Set.range (batchUnit (d := d) h)) : batchPerm h σ i u = u :=
  Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hu

/-- The lists of scaled rows in one batch and one row position. -/
def batchLists (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin L)
    (p : Fin N × Fin d) (i : Fin k) (x : Fin m) (s : Fin d) : ℝ :=
  Real.sqrt d * frame F i j (batchUnit h (p, x)) s

theorem batchLists_norm (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin L)
    (p : Fin N × Fin d) (i : Fin k) (x : Fin m) : ∑ s, batchLists h F j p i x s ^ 2 = d := by
  simp only [batchLists, mul_pow]
  rw [← Finset.mul_sum, frame_row, Real.sq_sqrt (Nat.cast_nonneg d), mul_one]

theorem relabeledFrames_permMatrix
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) (i : Fin k) (j : Fin L)
    (π : Equiv.Perm (Fin c × Fin d)) (hP : P i j = π.permMatrix ℝ) (x : Fin c × Fin d)
    (s : Fin d) : relabeledFrames F P i j x s = frame F i j (π x) s := by
  rw [relabeledFrames, hP, Matrix.mul_apply]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

theorem abs_frame_mul_le (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (i l : Fin k) (j : Fin L) (x x' : Fin c × Fin d) (s t : Fin d) :
    |frame F i j x s * frame F l j x' t| ≤ 1 := by
  have h1 : frame F i j x s ^ 2 ≤ 1 := by
    rw [← frame_row F i j x]
    exact Finset.single_le_sum (f := fun s => frame F i j x s ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ s)
  have h2 : frame F l j x' t ^ 2 ≤ 1 := by
    rw [← frame_row F l j x']
    exact Finset.single_le_sum (f := fun s => frame F l j x' s ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ t)
  rw [abs_le]
  constructor <;>
    nlinarith [sq_nonneg (frame F i j x s + frame F l j x' t),
      sq_nonneg (frame F i j x s - frame F l j x' t)]

/-- The joint Gram matrix of the assembled permutations is the average of the batch matrices, up to
the few blocks that are left over. -/
theorem abs_batchGram_sub_le (hN : 1 ≤ N) (hm : 1 ≤ m) (hd : 1 ≤ d) (hc : c ≤ N * m + N)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin L)
    (σ : Fin N × Fin d → Fin k → Equiv.Perm (Fin m)) (u v : Fin k × Fin d) :
    |(∑ x, frame F u.1 j (batchPerm h σ u.1 x) u.2 * frame F v.1 j (batchPerm h σ v.1 x) v.2) / c -
      (∑ p, matchMat (σ p) (batchLists h F j p) u v) / (N * d)| ≤ 2 * N * d / c := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hcN : (N * m : ℝ) ≤ c := by exact_mod_cast h
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) hcN
  have hc1 : (c : ℝ) ≤ N * m + N := by exact_mod_cast hc
  let g : Fin c × Fin d → ℝ := fun x =>
    frame F u.1 j (batchPerm h σ u.1 x) u.2 * frame F v.1 j (batchPerm h σ v.1 x) v.2
  let I : Finset (Fin c × Fin d) := Finset.univ.map (batchUnit (d := d) h)
  have hsplit : ∑ x, g x = ∑ x ∈ I, g x + ∑ x ∈ Iᶜ, g x := (Finset.sum_add_sum_compl I g).symm
  have hI : ∑ x ∈ I, g x = m / d * ∑ p, matchMat (σ p) (batchLists h F j p) u v := by
    rw [Finset.sum_map, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [g, batchPerm_batchUnit, matchMat, Matrix.of_apply, batchLists]
    rw [mul_div_assoc', div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    rw [eq_comm, mul_div_assoc', mul_div_assoc', div_div, mul_comm (d : ℝ) (m : ℝ),
      mul_div_mul_left _ _ hm0.ne',
      Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 := Real.mul_self_sqrt hd0.le
    rw [div_eq_iff hd0.ne']
    linear_combination (frame F u.1 j (batchUnit h (p, σ p u.1 x)) u.2 *
      frame F v.1 j (batchUnit h (p, σ p v.1 x)) v.2) * h1
  have hIcard : (I.card : ℝ) = N * d * m := by simp [I]
  have hIc : |∑ x ∈ Iᶜ, g x| ≤ N * d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => abs_frame_mul_le F _ _ j _ _ _ _).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl, Nat.cast_sub
      (Finset.card_le_univ _), hIcard]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  set Y := ∑ p, matchMat (σ p) (batchLists h F j p) u v with hY
  have hYb : |Y| ≤ N * d * d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ =>
      abs_matchMat_le hm (σ p) (batchLists_norm h F j p) u v).trans (le_of_eq ?_)
    simp
  have hmain : (∑ x, g x) / c - Y / (N * d) =
      (∑ x ∈ Iᶜ, g x) / c - (c - N * m) / (c * (N * d)) * Y := by
    rw [hsplit, hI]; field_simp; ring
  rw [hmain]
  refine (abs_sub _ _).trans ?_
  have h1 : |(∑ x ∈ Iᶜ, g x) / c| ≤ N * d / c := by
    rw [abs_div, abs_of_pos hc0]; exact div_le_div_of_nonneg_right hIc hc0.le
  have h2 : |(c - N * m) / (c * (N * d)) * Y| ≤ N * d / c := by
    have h3 : 0 ≤ ((c : ℝ) - N * m) / (c * (N * d)) := div_nonneg (by linarith) (by positivity)
    rw [abs_mul, abs_of_nonneg h3]
    calc ((c : ℝ) - N * m) / (c * (N * d)) * |Y| ≤ N / (c * (N * d)) * (N * d * d) := by
          gcongr
          linarith
      _ = N * d / c := by field_simp
  have h4 : 2 * (N : ℝ) * d / c = N * d / c + N * d / c := by ring
  rw [h4]
  exact add_le_add h1 h2

end

end SharpLossBarrierAveragingAnyFixedNumberJointly
