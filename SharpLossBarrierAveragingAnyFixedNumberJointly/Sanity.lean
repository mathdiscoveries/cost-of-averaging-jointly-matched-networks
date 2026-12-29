/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Main
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests of the definitions and witnesses for the hypotheses

Part 1 has, for each definition, tests that hold and tests that fail. Part 2 has, for each compared
theorem, values that satisfy all its hypotheses together. The witnesses whose names end in `_inner`
satisfy conditions that stand inside the statements.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly.Sanity

open SharpLossBarrierAveragingAnyFixedNumberJointly
open MeasureTheory

/-! ## 1. Tests of the definitions -/

/-! ### `haarOrthogonal` and `haarStackLaw` -/

theorem haarOrthogonal_univ (d : ℕ) : haarOrthogonal d Set.univ = 1 :=
  Measure.haarMeasure_self

/-- Left translation by a fixed orthogonal matrix does not change the law. -/
theorem haarOrthogonal_map_mul_left (d : ℕ) (U : Matrix.orthogonalGroup (Fin d) ℝ) :
    Measure.map (fun V => U * V) (haarOrthogonal d) = haarOrthogonal d :=
  (Measure.isMulLeftInvariant_haarMeasure _).map_mul_left_eq_self U

/-- The Haar law on `O(1) = {1, -1}` is not concentrated at the identity. -/
theorem haarOrthogonal_ne_dirac : haarOrthogonal 1 ≠ Measure.dirac 1 := by
  intro h
  have hinv := haarOrthogonal_map_mul_left 1 (-1)
  have coe_neg_one :
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
    change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = -1
    simp
  have hne : (-1 : Matrix.orthogonalGroup (Fin 1) ℝ) ≠ 1 := by
    intro h1
    have h2 := congrArg (fun U : Matrix.orthogonalGroup (Fin 1) ℝ =>
      (U : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h1
    simp only [coe_neg_one] at h2
    norm_num at h2
  have h4 : Measure.map (fun V : Matrix.orthogonalGroup (Fin 1) ℝ => -1 * V) (Measure.dirac 1) =
      Measure.dirac (-1 * 1) :=
    Measure.map_dirac' (continuous_const_mul (-1 : Matrix.orthogonalGroup (Fin 1) ℝ)).measurable _
  rw [h, h4] at hinv
  have h3 := congrArg (fun μ => μ {(1 : Matrix.orthogonalGroup (Fin 1) ℝ)}) hinv
  simp only [mul_one] at h3
  rw [Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)] at h3
  simp [hne] at h3

instance isProbabilityMeasure_haarOrthogonal (d : ℕ) : IsProbabilityMeasure (haarOrthogonal d) :=
  ⟨haarOrthogonal_univ d⟩

theorem haarStackLaw_univ (k L c d : ℕ) : haarStackLaw k L c d Set.univ = 1 := by
  unfold haarStackLaw
  exact measure_univ

/-- Every single block has the Haar law. -/
theorem haarStackLaw_block (k L c d : ℕ) (i : Fin k × Fin L × Fin c) :
    Measure.map (fun F => F i) (haarStackLaw k L c d) = haarOrthogonal d :=
  (measurePreserving_eval (fun _ : Fin k × Fin L × Fin c => haarOrthogonal d) i).map_eq

theorem haarStackLaw_ne_zero : haarStackLaw 2 2 3 2 ≠ 0 := by
  intro h
  have h1 := haarStackLaw_univ 2 2 3 2
  rw [h] at h1
  simp at h1

/-! ### `blockCount` -/

theorem blockCount_zero (ρ : ℝ) : blockCount ρ 0 = 1 := by simp [blockCount]

/-- `e = 2.718…`, so one block of dimension `1` at rate `1` is rounded up to `3`. -/
theorem blockCount_one : blockCount 1 1 = 3 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  rw [blockCount, Nat.ceil_eq_iff (by norm_num)]
  norm_num
  constructor <;> linarith

theorem blockCount_not_floor : blockCount 1 1 ≠ 2 := by
  rw [blockCount_one]; norm_num

/-! ### `LabelClass`, `labelMatrices`, `IsLabeling` -/

theorem labelClass_cases (cls : LabelClass) :
    cls = LabelClass.ordinary ∨ cls = LabelClass.signed := by
  cases cls
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem labelClass_ne : LabelClass.ordinary ≠ LabelClass.signed := by
  intro h
  cases h

/-- The matrix that exchanges two units is an ordinary relabeling. -/
theorem swap_mem_ordinary : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∈
    labelMatrices LabelClass.ordinary := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- With one unit, a change of sign is a signed relabeling. -/
theorem neg_one_mem_signed : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ labelMatrices LabelClass.signed := by
  refine ⟨fun x => ⟨0, ?_, fun y _ => Subsingleton.elim _ _⟩,
    fun y => ⟨0, ?_, fun x _ => Subsingleton.elim _ _⟩, fun x y => Or.inr (Or.inr ?_)⟩
  · simp [Subsingleton.elim x 0]
  · simp [Subsingleton.elim y 0]
  · simp [Subsingleton.elim x 0, Subsingleton.elim y 0]

theorem neg_one_not_mem_ordinary :
    ¬ (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ labelMatrices LabelClass.ordinary := by
  rintro ⟨σ, h⟩
  have h1 := congrFun (congrFun h 0) 0
  have h2 : σ 0 = 0 := Subsingleton.elim _ _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, h2] at h1
  norm_num at h1

/-- Scaling a unit is not a relabeling, even with signs. -/
theorem two_not_mem_signed :
    ¬ (!![2] : Matrix (Fin 1) (Fin 1) ℝ) ∈ labelMatrices LabelClass.signed := by
  rintro ⟨-, -, h⟩
  have h1 := h 0 0
  norm_num at h1

/-- Two models may have different relabelings, as long as the first one keeps its labels. -/
theorem isLabeling_swap : IsLabeling LabelClass.ordinary
    (fun (i : Fin 2) (_ : Fin 2) =>
      if i = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else !![0, 1; 1, 0]) := by
  constructor
  · intro i j
    by_cases h : i = 0
    · simpa only [h, ite_true] using one_mem_labelMatrices LabelClass.ordinary
    · simpa only [h, ite_false] using swap_mem_ordinary
  · intro i j h
    have : i = 0 := Fin.ext h
    simp [this]

theorem isLabeling_one {k L : ℕ} {n : Type} [Fintype n] [DecidableEq n] (cls : LabelClass) :
    IsLabeling cls (fun (_ : Fin k) (_ : Fin L) => (1 : Matrix n n ℝ)) :=
  ⟨fun _ _ => one_mem_labelMatrices cls, fun _ _ _ => rfl⟩

/-- The first model may not be relabeled. -/
theorem not_isLabeling_first :
    ¬ IsLabeling LabelClass.ordinary
      (fun (_ : Fin 2) (_ : Fin 2) => (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  have h1 := congrFun (congrFun (h.2 0 0 rfl) 0) 0
  simp at h1

/-! ### `frame` and `relabeledFrames` -/

/-- Blocks `1` and `-1` in dimension `1`, stacked in this order. The number `b` of the block decides
which one is used. -/
def signBlocks : Fin 2 × Fin 2 × Fin 2 → Matrix.orthogonalGroup (Fin 1) ℝ :=
  fun x => if x.2.2 = 0 then 1 else -1

theorem frame_signBlocks (i j : Fin 2) :
    frame signBlocks i j (0, 0) 0 = 1 ∧ frame signBlocks i j (1, 0) 0 = -1 := by
  have coe_neg_one :
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
    change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = -1
    simp
  simp [frame, signBlocks, coe_neg_one]

theorem frame_signBlocks_ne : frame signBlocks 0 0 (1, 0) 0 ≠ 1 := by
  rw [(frame_signBlocks 0 0).2]; norm_num

/-- The labeling that exchanges the two units of model `1` in every layer. -/
def swapUnits : Fin 2 → Fin 2 → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
  fun i _ => if i = 0 then 1 else Matrix.of fun x y => if x.1 = y.1 then 0 else 1

theorem relabeledFrames_swapUnits (j : Fin 2) :
    relabeledFrames signBlocks swapUnits 1 j (0, 0) 0 = -1 ∧
      relabeledFrames signBlocks swapUnits 1 j (1, 0) 0 = 1 := by
  have coe_neg_one :
      ((-1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
    change (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = -1
    simp
  constructor <;>
    simp [relabeledFrames, Matrix.mul_apply, Fintype.sum_prod_type, swapUnits, frame, signBlocks,
      coe_neg_one]

theorem relabeledFrames_swapUnits_ne :
    relabeledFrames signBlocks swapUnits 1 0 ≠ frame signBlocks 1 0 := by
  intro h
  have h1 := congrFun (congrFun h (0, 0)) 0
  rw [(relabeledFrames_swapUnits 0).1, (frame_signBlocks 1 0).1] at h1
  norm_num at h1

/-! ### `Weights`, `outputScale`, `frameWeights`, `averageWeights` -/

/-- A network with one unit in each of two hidden layers and the weights `2, 3, 11`. -/
def smallNet : Weights 2 1 (Fin 1) where
  first := !![2]
  mid := fun _ => !![3]
  last := !![11]

theorem weights_determined (W : Weights 2 1 (Fin 1)) (h1 : W.first = !![2])
    (h2 : ∀ j, W.mid j = !![3]) (h3 : W.last = !![11]) : W = smallNet := by
  cases W
  simp only [smallNet, Weights.mk.injEq]
  exact ⟨h1, funext h2, h3⟩

theorem weights_ne : (⟨!![2], fun _ => !![3], !![11]⟩ : Weights 2 1 (Fin 1)) ≠
    ⟨!![2], fun _ => !![4], !![11]⟩ := by
  intro h
  have h1 := congrFun (congrFun (congrFun (congrArg Weights.mid h) 0) 0) 0
  norm_num at h1

theorem outputScale_value : outputScale 1 1 2 = 1 / 4 := by norm_num [outputScale]

theorem outputScale_ne : outputScale 1 1 2 ≠ 1 / 2 := by rw [outputScale_value]; norm_num

/-- Frames `2` and `5` with `c = 2` and `g = 3` give the weights `2`, `5·2/2 = 5` and
`3·5/2 = 15/2`. -/
theorem frameWeights_value :
    let W := frameWeights (d := 1) (n := Fin 1) le_rfl 2 3
      (fun j : Fin 2 => if j = 0 then !![2] else !![5])
    W.first 0 0 = 2 ∧ W.mid 0 0 0 = 5 ∧ W.last 0 0 = 15 / 2 := by
  norm_num [frameWeights, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply]

/-- The final weight matrix uses the last frame, not the first. -/
theorem frameWeights_last_ne :
    (frameWeights (d := 1) (n := Fin 1) le_rfl 2 3
      (fun j : Fin 2 => if j = 0 then !![2] else !![5])).last 0 0 ≠ 3 := by
  norm_num [frameWeights]

theorem averageWeights_value :
    (averageWeights ![1 / 4, 3 / 4] ![smallNet, ⟨!![6], fun _ => !![7], !![3]⟩]).first 0 0 = 5 ∧
    (averageWeights ![1 / 4, 3 / 4] ![smallNet, ⟨!![6], fun _ => !![7], !![3]⟩]).mid 0 0 0 = 6 ∧
    (averageWeights ![1 / 4, 3 / 4] ![smallNet, ⟨!![6], fun _ => !![7], !![3]⟩]).last 0 0 = 5 := by
  norm_num [averageWeights, smallNet, Fin.sum_univ_two]

/-- The coefficients are those given, not the uniform ones. -/
theorem averageWeights_ne :
    (averageWeights ![1 / 4, 3 / 4] ![smallNet, ⟨!![6], fun _ => !![7], !![3]⟩]).first 0 0 ≠ 4 := by
  rw [averageWeights_value.1]; norm_num

/-! ### `hiddenMap` and `maskedMap` -/

/-- With mask entries `5` and `7` the second hidden layer has the value `7·3·5·2 = 210`. -/
theorem hiddenMap_value :
    hiddenMap smallNet ![fun _ => 5, fun _ => 7] 0 Nat.two_pos 0 0 = 10 ∧
      hiddenMap smallNet ![fun _ => 5, fun _ => 7] 1 Nat.one_lt_two 0 0 = 210 := by
  norm_num [hiddenMap, smallNet, Matrix.mul_apply, Matrix.diagonal_mul,
    Matrix.vecMul, dotProduct]

/-- The mask of the second layer matters. -/
theorem hiddenMap_ne : hiddenMap smallNet ![fun _ => 5, fun _ => 7] 1 Nat.one_lt_two 0 0 ≠ 30 := by
  rw [hiddenMap_value.2]; norm_num

theorem maskedMap_value :
    maskedMap le_rfl smallNet ![fun _ => 5, fun _ => 7] 0 0 = 2310 ∧
      maskedMap le_rfl smallNet (fun _ _ => 1) 0 0 = 66 := by
  norm_num [maskedMap, hiddenMap, smallNet, Matrix.mul_apply, Matrix.diagonal_mul,
    Matrix.vecMul, dotProduct]

theorem maskedMap_ne : maskedMap le_rfl smallNet ![fun _ => 5, fun _ => 7] 0 0 ≠ 66 := by
  rw [maskedMap_value.1]; norm_num

/-! ### `frobSq`, `maskLaw`, `risk` -/

theorem frobSq_value : frobSq !![(1 : ℝ), 2; 3, 4] = 30 := by
  norm_num [frobSq, Fin.sum_univ_two]

theorem frobSq_ne : frobSq !![(1 : ℝ), 2; 3, 4] ≠ 10 := by rw [frobSq_value]; norm_num

/-- For `a > 0` a mask entry has mean `1` and variance `a`. -/
theorem maskLaw_moments {a : ℝ} (ha : 0 < a) :
    ∫ x, x ∂(maskLaw a) = 1 ∧ ∫ x, (x - 1) ^ 2 ∂(maskLaw a) = a := by
  rw [integral_maskLaw ha, integral_maskLaw ha]
  constructor
  · field_simp; ring
  · field_simp; ring

theorem maskLaw_ne_dirac : maskLaw 1 ≠ Measure.dirac 1 := by
  intro h
  have h1 := (maskLaw_moments one_pos).2
  rw [h, integral_dirac] at h1
  norm_num at h1

/-- All blocks equal to the identity. All the networks are then the same. -/
def oneBlocks (k L c d : ℕ) : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ :=
  fun _ => 1

/-- One of the networks of the finding, for `d = 1`, `c = 1`, `L = 2` and `a = 1`: here `g = 1/4`,
and the loss is `1 - g = 3/4`. -/
theorem risk_value : risk le_rfl 1 (frameWeights (L := 2) le_rfl 1 (outputScale 1 1 2)
    (relabeledFrames (oneBlocks 1 2 1 1) (fun _ _ => 1) 0)) = 3 / 4 := by
  have h := (vertex_networks (k := 1) (c := 1) (d := 1) (le_refl 2) 1 one_pos le_rfl
    (oneBlocks 1 2 1 1) LabelClass.ordinary (fun _ _ => 1) (isLabeling_one _) 0).2.1
  rw [h, outputScale_value]
  norm_num

/-- The loss is not the loss `(1 - g)² = 9/16` without dropout. -/
theorem risk_ne : risk le_rfl 1 (frameWeights (L := 2) le_rfl 1 (outputScale 1 1 2)
    (relabeledFrames (oneBlocks 1 2 1 1) (fun _ _ => 1) 0)) ≠ (1 - 1 / 4) ^ 2 := by
  rw [risk_value]; norm_num

/-! ### `excess`, `probVectors`, `minimaxExcess` -/

/-- With all coefficients equal to `0` the averaged network is zero and has loss `d`, so the
excess is `g`. -/
theorem excess_zero {k L c d : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (hd : 1 ≤ d)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) :
    excess hL a F P 0 = outputScale a c L := by
  have := isProbabilityMeasure_maskLaw ha
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h : ∀ W : Fin k → Weights L d (Fin c × Fin d), risk hL a (averageWeights 0 W) = d := by
    intro W
    have h1 : ∀ D, frobSq (maskedMap hL (averageWeights 0 W) D - 1) = d := by
      intro D
      have h2 : maskedMap hL (averageWeights 0 W) D = 0 := by
        simp [maskedMap, averageWeights]
      rw [h2, ← frobSq_one d]
      simp [frobSq]
    simp only [risk, h1, integral_const, probReal_univ, one_smul]
  rw [excess, h]
  field_simp
  ring

theorem excess_ne {c d : ℕ} (hd : 1 ≤ d) (hc : 1 ≤ c)
    (F : Fin 2 × Fin 2 × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin 2 → Fin 2 → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) :
    excess le_rfl 1 F P 0 ≠ 0 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rw [excess_zero le_rfl one_pos hd, outputScale]
  positivity

theorem uniform_mem_probVectors : (fun _ => 1 / 3 : Fin 3 → ℝ) ∈ probVectors 3 := by
  constructor
  · intro i; norm_num
  · norm_num

theorem not_mem_probVectors : ¬ (![2, -1] : Fin 2 → ℝ) ∈ probVectors 2 := by
  rintro ⟨h, -⟩
  have := h 1
  norm_num at this

/-- With one model there is nothing to average, and the barrier is `0`. -/
theorem minimaxExcess_one_model {L c d : ℕ} (hL : 2 ≤ L) (cls : LabelClass) {a : ℝ} (ha : 0 < a)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (F : Fin 1 × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) :
    minimaxExcess hL cls a F (probVectors 1) = 0 := by
  have hT : probVectors 1 = {Pi.single 0 1} := by
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      funext i
      rw [Subsingleton.elim i 0]
      simpa using h
    · rintro rfl
      refine ⟨fun i => ?_, by simp⟩
      rw [Subsingleton.elim i 0]
      simp
  have hset : {v | ∃ P : Fin 1 → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ,
      IsLabeling cls P ∧ v = sSup ((fun p => excess hL a F P p) '' probVectors 1)} = {0} := by
    ext v
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, hP, rfl⟩
      rw [hT, Set.image_singleton, csSup_singleton]
      exact (vertex_networks hL a ha hc F cls P hP 0).2.2 hd
    · rintro rfl
      refine ⟨fun _ _ => 1, isLabeling_one cls, ?_⟩
      rw [hT, Set.image_singleton, csSup_singleton]
      exact ((vertex_networks hL a ha hc F cls _ (isLabeling_one cls) 0).2.2 hd).symm
  rw [minimaxExcess, hset, csInf_singleton]

/-- When only the coefficients `0` are tested, the minimax value is `g`, for any number of models.
-/
theorem minimaxExcess_zero_point {k L c d : ℕ} (hL : 2 ≤ L) (cls : LabelClass) {a : ℝ} (ha : 0 < a)
    (hd : 1 ≤ d) (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) :
    minimaxExcess hL cls a F {0} = outputScale a c L := by
  have hset : {v | ∃ P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ,
      IsLabeling cls P ∧ v = sSup ((fun p => excess hL a F P p) '' {0})} = {outputScale a c L} := by
    ext v
    simp only [Set.image_singleton, csSup_singleton, excess_zero hL ha hd, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨fun _ _ => 1, isLabeling_one cls, h⟩⟩
  rw [minimaxExcess, hset, csInf_singleton]

theorem minimaxExcess_ne (cls : LabelClass)
    (F : Fin 2 × Fin 2 × Fin 1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    minimaxExcess le_rfl cls 1 F {0} ≠ 0 := by
  rw [minimaxExcess_zero_point le_rfl cls one_pos le_rfl, outputScale_value]
  norm_num

/-! ### `pairPoints` and `firstMidpoints` -/

theorem mem_pairPoints : (![1 / 4, 0, 3 / 4] : Fin 3 → ℝ) ∈ pairPoints 3 := by
  refine ⟨⟨fun i => ?_, ?_⟩, 0, 2, fun m h0 h2 => ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]
  · fin_cases m
    · exact absurd rfl h0
    · rfl
    · exact absurd rfl h2

theorem uniform_not_mem_pairPoints : ¬ (fun _ => 1 / 3 : Fin 3 → ℝ) ∈ pairPoints 3 := by
  rintro ⟨-, i, l, h⟩
  have h1 : ∀ i l : Fin 3, ∃ m : Fin 3, m ≠ i ∧ m ≠ l := by decide
  obtain ⟨m, hi, hl⟩ := h1 i l
  have := h m hi hl
  norm_num at this

theorem mem_firstMidpoints : (![1 / 2, 0, 1 / 2, 0] : Fin 4 → ℝ) ∈ firstMidpoints 4 := by
  refine ⟨0, 2, by decide, by decide, ?_⟩
  funext m
  fin_cases m <;> simp

/-- A midpoint that uses the fourth model is not among the three. -/
theorem not_mem_firstMidpoints : ¬ (![1 / 2, 0, 0, 1 / 2] : Fin 4 → ℝ) ∈ firstMidpoints 4 := by
  rintro ⟨i, l, hil, hl, h⟩
  have h3 := congrFun h 3
  have hil' : (i : ℕ) < l := hil
  have hl3 : (3 : Fin 4) ≠ l := fun h0 => by have := congrArg Fin.val h0; simp at this; omega
  have hi3 : (3 : Fin 4) ≠ i := fun h0 => by have := congrArg Fin.val h0; simp at this; omega
  simp [Pi.single_eq_of_ne hl3, Pi.single_eq_of_ne hi3] at h3

/-! ### `rate`, `rateInv`, `cost`, `envelope`, `thresholdDepth` -/

/-- The rate vanishes at the left end `1/k`. -/
theorem rate_left_end {k : ℕ} (hk : 2 ≤ k) : rate k (1 / k) = 0 := by
  have h0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (k : ℝ) ≠ 0 := by linarith
  have h2 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (k : ℝ) * (1 - 1 / k) / (k - 1) = 1 := by field_simp
  rw [rate, h3, mul_one_div_cancel h1]
  simp

theorem rate_three_quarters : rate 2 (3 / 4) = -Real.log (3 / 4) / 2 := by
  rw [rate_two (by norm_num) (by norm_num)]
  norm_num

theorem rate_three_quarters_ne : rate 2 (3 / 4) ≠ 0 := by
  rw [rate_three_quarters]
  have : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  linarith

theorem rateInv_zero : rateInv 2 0 = 1 / 2 := by
  rw [rateInv_two le_rfl]; simp

/-- The point `3/4` is the inverse of its own rate. -/
theorem rateInv_three_quarters : rateInv 2 (-Real.log (3 / 4) / 2) = 3 / 4 := by
  have h : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  rw [rateInv_two (by linarith)]
  have h1 : -2 * (-Real.log (3 / 4) / 2) = Real.log (3 / 4) := by ring
  rw [h1, Real.exp_log (by norm_num)]
  have h2 : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
  rw [h2, Real.sqrt_sq (by norm_num)]
  norm_num

theorem rateInv_zero_ne : rateInv 2 0 ≠ 1 := by rw [rateInv_zero]; norm_num

theorem cost_zero : cost 2 2 0 = 9 / 16 := by rw [cost, rateInv_zero]; norm_num

theorem cost_zero_ne : cost 2 2 0 ≠ 0 := by rw [cost_zero]; norm_num

/-- With no budget every rate of positive weight is zero, so the least average cost is the cost
at zero. -/
theorem envelope_zero (k L : ℕ) : envelope k L 0 = cost k L 0 := by
  have hset : {v | ∃ (m : ℕ) (θ r : Fin m → ℝ), 1 ≤ m ∧ (∀ i, 0 ≤ θ i) ∧ (∀ i, 0 ≤ r i) ∧
      ∑ i, θ i = 1 ∧ ∑ i, θ i * r i ≤ 0 ∧ v = ∑ i, θ i * cost k L (r i)} = {cost k L 0} := by
    ext v
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨m, θ, r, -, hθ, hr, hsum, hle, rfl⟩
      have h0 : ∀ i, θ i * r i = 0 := by
        have h1 : ∑ i, θ i * r i = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (hr i))
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hθ i) (hr i)).mp h1 i
          (Finset.mem_univ i)
      have h2 : ∀ i, θ i * cost k L (r i) = θ i * cost k L 0 := by
        intro i
        rcases mul_eq_zero.mp (h0 i) with h | h
        · rw [h, zero_mul, zero_mul]
        · rw [h]
      rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, hsum, one_mul]
    · rintro rfl
      exact ⟨1, fun _ => 1, fun _ => 0, le_rfl, fun _ => zero_le_one, fun _ => le_rfl, by simp,
        by simp, by simp⟩
  rw [envelope, hset, csInf_singleton]

theorem envelope_zero_ne : envelope 2 2 0 ≠ 0 := by rw [envelope_zero]; exact cost_zero_ne

theorem thresholdDepth_values :
    thresholdDepth 2 = 7 ∧ thresholdDepth 3 = 5 ∧ thresholdDepth 4 = 4 ∧
      (∀ k, 5 ≤ k → k ≤ 11 → thresholdDepth k = 3) ∧ ∀ k, 12 ≤ k → thresholdDepth k = 2 := by
  refine ⟨rfl, rfl, rfl, fun k h1 h2 => ?_, fun k h => ?_⟩
  · rw [thresholdDepth, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left h2]
  · rw [thresholdDepth, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

theorem thresholdDepth_ne : thresholdDepth 12 ≠ 3 := by decide

/-! ### `matchedGrams`, `gramRegion`, `gramDist` -/

/-- When all the frames are equal and the labels are kept, every block of the matrix is the
identity. -/
theorem mem_matchedGrams {k L c d : ℕ} (hc : 1 ≤ c) (cls : LabelClass) (j : Fin L) :
    (Matrix.of fun x y : Fin k × Fin d => if x.2 = y.2 then (1 : ℝ) else 0) ∈
      matchedGrams cls (oneBlocks k L c d) j := by
  have hc0 : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    exact this.ne'
  refine ⟨fun _ _ => 1, isLabeling_one cls, ?_⟩
  ext x y
  have h : relabeledFrames (oneBlocks k L c d) (fun _ _ => 1) y.1 j =
      relabeledFrames (oneBlocks k L c d) (fun _ _ => 1) x.1 j := by
    simp only [relabeledFrames, Matrix.one_mul]
    rfl
  rw [Matrix.of_apply, Matrix.of_apply, h,
    relabeledFrames_transpose_mul (oneBlocks k L c d) (isLabeling_one cls), Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_div_assoc, mul_div_cancel₀ _ hc0]

/-- The diagonal blocks are the identity, so the zero matrix does not occur. -/
theorem zero_not_mem_matchedGrams (cls : LabelClass)
    (F : Fin 2 × Fin 2 × Fin 1 → Matrix.orthogonalGroup (Fin 1) ℝ) :
    ¬ (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) ∈ matchedGrams cls F 0 := by
  rintro ⟨P, hP, h⟩
  have h1 := congrFun (congrFun h (0, 0)) (0, 0)
  rw [Matrix.of_apply, relabeledFrames_transpose_mul F hP] at h1
  norm_num at h1

/-- The identity matrix, for which all models are uncorrelated, is in the region for every
`ρ ≥ 0`. -/
theorem one_mem_gramRegion (k d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) ∈ gramRegion k d ρ := by
  refine ⟨Matrix.PosDef.one, fun i s t => ?_, fun A hA => ?_⟩
  · simp [Matrix.one_apply]
  · have hinj : Function.Injective (fun x : {i // i ∈ A} × Fin d => ((x.1 : Fin k), x.2)) := by
      rintro ⟨i, s⟩ ⟨l, t⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) h.2
    rw [Matrix.submatrix_one _ hinj, Matrix.det_one, Real.log_one, neg_zero, zero_div]
    have : (2 : ℝ) ≤ A.card := by exact_mod_cast hA
    exact mul_nonneg (by linarith) hρ

/-- Correlated models have a positive cost, so they are not allowed when `ρ = 0`. -/
theorem correlated_not_mem_gramRegion :
    ¬ (Matrix.of fun x y : Fin 2 × Fin 1 => if x = y then (1 : ℝ) else 1 / 2) ∈
      gramRegion 2 1 0 := by
  rintro ⟨-, -, h⟩
  have h1 := h Finset.univ (by simp)
  let e : {i : Fin 2 // i ∈ Finset.univ} × Fin 1 ≃ Fin 2 :=
    (Equiv.prodUnique _ _).trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hdet : ((Matrix.of fun x y : Fin 2 × Fin 1 => if x = y then (1 : ℝ) else 1 / 2).submatrix
      (fun x : {i : Fin 2 // i ∈ Finset.univ} × Fin 1 => ((x.1 : Fin 2), x.2))
      (fun x : {i : Fin 2 // i ∈ Finset.univ} × Fin 1 => ((x.1 : Fin 2), x.2))).det = 3 / 4 := by
    have : (Matrix.of fun x y : Fin 2 × Fin 1 => if x = y then (1 : ℝ) else 1 / 2).submatrix
        (fun x : {i : Fin 2 // i ∈ Finset.univ} × Fin 1 => ((x.1 : Fin 2), x.2))
        (fun x : {i : Fin 2 // i ∈ Finset.univ} × Fin 1 => ((x.1 : Fin 2), x.2)) =
        (!![1, 1 / 2; 1 / 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).submatrix e e := by
      ext ⟨⟨i, _⟩, s⟩ ⟨⟨l, _⟩, t⟩
      fin_cases i <;> fin_cases l <;> fin_cases s <;> fin_cases t <;> simp [e]
    rw [this, Matrix.det_submatrix_equiv_self, Matrix.det_fin_two]
    norm_num
  rw [hdet] at h1
  have h2 : Real.log (3 / 4) < 0 := Real.log_neg (by norm_num) (by norm_num)
  norm_num at h1
  linarith

open scoped Matrix.Norms.L2Operator in
theorem gramDist_self {n : Type} [Fintype n] [DecidableEq n] (U : Set (Matrix n n ℝ)) :
    gramDist U U = 0 := by
  rw [gramDist]
  exact Metric.hausdorffEDist_self

open scoped Matrix.Norms.L2Operator in
theorem gramDist_ne :
    gramDist {(0 : Matrix (Fin 1) (Fin 1) ℝ)} {(1 : Matrix (Fin 1) (Fin 1) ℝ)} ≠ 0 := by
  intro h
  rw [gramDist, Metric.hausdorffEDist_zero_iff_closure_eq_closure, closure_singleton,
    closure_singleton] at h
  have h1 := congrFun (congrFun (Set.singleton_injective h) 0) 0
  norm_num at h1

/-! ## 2. Witnesses for the hypotheses -/

theorem isCompact_univ_orthogonalGroup_nonvacuous : ∃ (_ : ℕ), True := ⟨2, trivial⟩

theorem simplex_matching_limit_nonvacuous :
    ∃ (k L : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ L) (a ρ : ℝ) (_ : 0 < a) (_ : 0 < ρ), True :=
  ⟨2, 2, le_rfl, le_rfl, 1, 1, one_pos, one_pos, trivial⟩

theorem joint_matching_event_nonvacuous :
    ∃ (k L : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ L) (a ρ : ℝ) (_ : 0 < a) (_ : 0 < ρ), True :=
  ⟨3, 2, by decide, le_rfl, 1, 1, one_pos, one_pos, trivial⟩

/-- The same with `k ≥ 3`, the extra condition in part 4 of `joint_matching_event`. The two sets of
coefficients in this part are then nonempty. -/
theorem joint_matching_event_inner :
    ∃ (k L : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ L) (a ρ : ℝ) (_ : 0 < a) (_ : 0 < ρ),
      3 ≤ k ∧ (firstMidpoints k).Nonempty ∧ (pairPoints k).Nonempty :=
  ⟨3, 2, by decide, le_rfl, 1, 1, one_pos, one_pos, le_rfl, firstMidpoints_nonempty le_rfl,
    (firstMidpoints_nonempty le_rfl).mono (firstMidpoints_subset_pairPoints 3)⟩

theorem two_model_limit_nonvacuous :
    ∃ (L : ℕ) (_ : 2 ≤ L) (a ρ : ℝ) (_ : 0 < a) (_ : 0 < ρ), True :=
  ⟨2, le_rfl, 1, 1, one_pos, one_pos, trivial⟩

theorem rate_bijective_nonvacuous : ∃ (k : ℕ) (_ : 2 ≤ k), True := ⟨2, le_rfl, trivial⟩

theorem envelope_shape_nonvacuous : ∃ (k L : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ L), True :=
  ⟨2, 2, le_rfl, le_rfl, trivial⟩

/-- Both cases of `envelope_shape` occur, already for two models. -/
theorem envelope_shape_inner :
    (∃ (k L : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ L), L < thresholdDepth k) ∧
      ∃ (k L : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ L), thresholdDepth k ≤ L :=
  ⟨⟨2, 6, le_rfl, by decide, by decide⟩, ⟨2, 7, le_rfl, by decide, by decide⟩⟩

theorem vertex_networks_nonvacuous :
    ∃ (k L c d : ℕ) (_ : 2 ≤ L) (a : ℝ) (_ : 0 < a) (_ : 1 ≤ c)
      (_ : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (cls : LabelClass)
      (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) (_ : IsLabeling cls P)
      (_ : Fin k), True :=
  ⟨2, 2, 3, 2, le_rfl, 1, one_pos, by decide, oneBlocks 2 2 3 2, LabelClass.signed, fun _ _ => 1,
    isLabeling_one _, 0, trivial⟩

theorem minimax_attained_nonvacuous :
    ∃ (_ L _ _ : ℕ) (_ : 2 ≤ L) (a : ℝ) (_ : 0 < a), True :=
  ⟨3, 2, 4, 2, le_rfl, 1, one_pos, trivial⟩

/-- A set of coefficients that satisfies the conditions inside `minimax_attained`. -/
theorem minimax_attained_inner :
    ∃ T : Set (Fin 3 → ℝ), T ⊆ probVectors 3 ∧ IsCompact T ∧ T.Nonempty :=
  ⟨probVectors 3, subset_rfl, isCompact_probVectors 3, _, uniform_probVector_mem (by decide)⟩

end SharpLossBarrierAveragingAnyFixedNumberJointly.Sanity
