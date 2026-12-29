/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.OpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite nets of matrices

Section 1 of the written proof partitions a cube of matrix entries into small cells and takes a
representative in every occupied cell. Section 3 uses the same construction for the target set.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open scoped Matrix.Norms.L2Operator

/-- Representatives of the occupied cells of a cube. -/
theorem exists_net {ι : Type} [Fintype ι] [DecidableEq ι] (U : Set (ι → ℝ))
    (hU : ∀ t ∈ U, ∀ i, |t i| ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    ∃ V : Finset (ι → ℝ), (∀ v ∈ V, v ∈ U) ∧ V.card ≤ (3 * N) ^ Fintype.card ι ∧
      ∀ t ∈ U, ∃ v ∈ V, ∀ i, |t i - v i| ≤ 1 / N := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let cell : (ι → ℝ) → ι → ℤ := fun t i => ⌊N * t i⌋
  let box : Finset (ι → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  have hbox : ∀ t ∈ U, cell t ∈ box := by
    intro t ht
    rw [Fintype.mem_piFinset]
    intro i
    obtain ⟨h1, h2⟩ := abs_le.mp (hU t ht i)
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith
    · have : (⌊(N : ℝ) * t i⌋ : ℝ) ≤ N := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast this
  let occ : Finset (ι → ℤ) := box.filter fun q => ∃ t ∈ U, cell t = q
  have hocc : ∀ q : {q // q ∈ occ}, ∃ t ∈ U, cell t = q.1 := fun q =>
    (Finset.mem_filter.mp q.2).2
  choose rep hrep hcell using hocc
  refine ⟨occ.attach.image rep, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    exact hrep q
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
    refine Nat.pow_le_pow_left ?_ _
    omega
  · intro t ht
    have hmem : cell t ∈ occ := Finset.mem_filter.mpr ⟨hbox t ht, t, ht, rfl⟩
    refine ⟨rep ⟨cell t, hmem⟩, Finset.mem_image.mpr ⟨_, Finset.mem_attach _ _, rfl⟩, fun i => ?_⟩
    have h1 : ⌊(N : ℝ) * rep ⟨cell t, hmem⟩ i⌋ = ⌊(N : ℝ) * t i⌋ :=
      congrFun (hcell ⟨cell t, hmem⟩) i
    have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
    rw [← mul_sub, abs_mul, abs_of_pos hN0, abs_sub_comm] at h2
    rw [le_div_iff₀ hN0]
    linarith

/-- Entrywise closeness controls the operator norm. -/
theorem opNorm_le_of_entries {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i j, |A i j| ≤ δ) :
    ‖A‖ ≤ Real.sqrt (Fintype.card m * Fintype.card n) * δ := by
  have h1 := opNorm_sq_le_frobSq A
  have h2 : frobSq A ≤ Fintype.card m * Fintype.card n * δ ^ 2 := by
    calc frobSq A ≤ ∑ _i : m, ∑ _j : n, δ ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.mp (h i j)).1
            (abs_le.mp (h i j)).2
      _ = _ := by simp; ring
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact h1.trans h2

end SharpLossBarrierAveragingAnyFixedNumberJointly
