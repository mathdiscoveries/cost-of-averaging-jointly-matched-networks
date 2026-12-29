/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Vertex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Matrix

/-!
# The minimum and the maximum are attained

There are finitely many labelings, and the excess loss of a fixed labeling is continuous in the
averaging coefficients. The written proof uses this at the end of Section 4.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Matrix

theorem labelMatrices_finite {n : Type} [Fintype n] [DecidableEq n] (cls : LabelClass) :
    (labelMatrices (n := n) cls).Finite := by
  have h : (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n => ({0, 1, -1} : Set ℝ)).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.toFinite _
  refine h.subset fun P hP x _ y _ => ?_
  cases cls with
  | ordinary =>
    obtain ⟨σ, rfl⟩ := hP
    by_cases hxy : σ x = y
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hxy]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hxy]
  | signed => simpa using hP.2.2 x y

theorem labelings_finite {k L : ℕ} {n : Type} [Fintype n] [DecidableEq n] (cls : LabelClass) :
    {P : Fin k → Fin L → Matrix n n ℝ | IsLabeling cls P}.Finite := by
  have h : (Set.univ.pi fun _ : Fin k => Set.univ.pi fun _ : Fin L =>
      labelMatrices (n := n) cls).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => labelMatrices_finite cls
  exact h.subset fun P hP i _ j _ => hP.1 i j

theorem isLabeling_const_one {k L : ℕ} {n : Type} [Fintype n] [DecidableEq n] (cls : LabelClass) :
    IsLabeling cls (fun (_ : Fin k) (_ : Fin L) => (1 : Matrix n n ℝ)) :=
  ⟨fun _ _ => one_mem_labelMatrices cls, fun _ _ _ => rfl⟩

section Continuity

variable {k L d : ℕ} {n : Type} [Fintype n] [DecidableEq n]

theorem continuous_maskedMap (hL : 2 ≤ L) (W : Fin k → Weights L d n) :
    Continuous fun q : (Fin k → ℝ) × (Fin L → n → ℝ) =>
      maskedMap hL (averageWeights q.1 W) q.2 := by
  have hsum : ∀ {m m' : Type} (M : Fin k → Matrix m m' ℝ),
      Continuous fun q : (Fin k → ℝ) × (Fin L → n → ℝ) => ∑ i, q.1 i • M i := fun M =>
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul continuous_const
  have hdiag : ∀ j : Fin L, Continuous fun q : (Fin k → ℝ) × (Fin L → n → ℝ) =>
      Matrix.diagonal (q.2 j) := fun j =>
    ((continuous_apply j).comp continuous_snd).matrix_diagonal
  have hhid : ∀ (j : ℕ) (hj : j < L), Continuous fun q : (Fin k → ℝ) × (Fin L → n → ℝ) =>
      hiddenMap (averageWeights q.1 W) q.2 j hj := by
    intro j
    induction j with
    | zero => exact fun hj => (hdiag _).matrix_mul (hsum _)
    | succ j ih =>
      exact fun hj => (hdiag _).matrix_mul ((hsum _).matrix_mul (ih (Nat.lt_of_succ_lt hj)))
  exact (hsum _).matrix_mul (hhid _ _)

/-- The mask law has finite support, so the loss is an integral over a compact set of a jointly
continuous function. -/
theorem continuous_risk (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (W : Fin k → Weights L d n) :
    Continuous fun p : Fin k → ℝ => risk hL a (averageWeights p W) := by
  have := isProbabilityMeasure_maskLaw ha
  set s : Set (Fin L → n → ℝ) := Set.univ.pi fun _ => Set.univ.pi fun _ => ({1 + a, 0} : Set ℝ)
    with hs
  have hsc : IsCompact s :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (Set.toFinite _).isCompact
  have hae : ∀ᵐ D ∂(Measure.pi fun _ : Fin L => Measure.pi fun _ : n => maskLaw a), D ∈ s := by
    have h : ∀ i : Fin L, ∀ᵐ x ∂(Measure.pi fun _ : Fin L => Measure.pi fun _ : n => maskLaw a),
        x i ∈ Set.univ.pi fun _ : n => ({1 + a, 0} : Set ℝ) := fun i =>
      (measurePreserving_eval (fun _ : Fin L => Measure.pi fun _ : n => maskLaw a)
        i).quasiMeasurePreserving.ae (ae_layerLaw ha)
    filter_upwards [ae_all_iff.mpr h] with x hx i _ using hx i
  have hcont : Continuous (Function.uncurry fun (p : Fin k → ℝ) (D : Fin L → n → ℝ) =>
      frobSq (maskedMap hL (averageWeights p W) D - 1)) := by
    change Continuous fun q : (Fin k → ℝ) × (Fin L → n → ℝ) => ∑ i, ∑ j,
      (maskedMap hL (averageWeights q.1 W) q.2 i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact (((continuous_maskedMap hL W).matrix_elem i j).sub continuous_const).pow 2
  have h := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : Fin L => Measure.pi fun _ : n => maskLaw a) hcont hsc
  rw [Measure.restrict_eq_self_of_ae_mem hae] at h
  exact h

end Continuity

theorem continuous_excess {k L c d : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) :
    Continuous (excess hL a F P) :=
  ((continuous_risk hL ha _).sub continuous_const).div_const _

theorem isCompact_probVectors (k : ℕ) : IsCompact (probVectors k) := by
  have h : IsCompact (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {p : Fin k → ℝ | ∀ i, 0 ≤ p i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const)
  · intro p hp i _
    refine ⟨hp.1 i, ?_⟩
    rw [← hp.2]
    exact Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)

theorem isCompact_pairPoints (k : ℕ) : IsCompact (pairPoints k) := by
  have h : pairPoints k = ⋃ i : Fin k, ⋃ l : Fin k,
      (probVectors k ∩ {p | ∀ m, m ≠ i → m ≠ l → p m = 0}) := by
    ext p
    simp only [pairPoints, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, i, l, h2⟩
      exact ⟨i, l, h1, h2⟩
    · rintro ⟨i, l, h1, h2⟩
      exact ⟨h1, i, l, h2⟩
  rw [h]
  refine isCompact_iUnion fun i => isCompact_iUnion fun l =>
    (isCompact_probVectors k).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply m) continuous_const

theorem firstMidpoints_finite (k : ℕ) : (firstMidpoints k).Finite := by
  refine (Set.finite_range fun q : Fin k × Fin k =>
    (Pi.single q.1 (1 / 2) + Pi.single q.2 (1 / 2) : Fin k → ℝ)).subset ?_
  rintro p ⟨i, l, -, -, rfl⟩
  exact ⟨(i, l), rfl⟩

theorem firstMidpoints_subset_pairPoints (k : ℕ) : firstMidpoints k ⊆ pairPoints k := by
  rintro p ⟨i, l, hil, -, rfl⟩
  refine ⟨⟨fun m => ?_, ?_⟩, i, l, fun m h1 h2 => ?_⟩
  · have h : ∀ j : Fin k, (0 : ℝ) ≤ (Pi.single j (1 / 2) : Fin k → ℝ) m := fun j => by
      rw [Pi.single_apply]; split_ifs <;> norm_num
    exact add_nonneg (h i) (h l)
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true]
    norm_num
  · rw [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero]

theorem firstMidpoints_nonempty {k : ℕ} (hk : 3 ≤ k) : (firstMidpoints k).Nonempty :=
  ⟨_, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp, by simp, rfl⟩

theorem uniform_probVector_mem {k : ℕ} (hk : 1 ≤ k) :
    (fun _ => 1 / (k : ℝ)) ∈ probVectors k := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hk
  refine ⟨fun _ => by positivity, ?_⟩
  simp [h]

/-- The value of one labeling, for the choice of the best labeling. -/
theorem exists_isMinOn_labeling {k L c d : ℕ} (hL : 2 ≤ L) (cls : LabelClass) (a : ℝ)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (T : Set (Fin k → ℝ)) :
    ∃ P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ, IsLabeling cls P ∧
      minimaxExcess hL cls a F T = sSup ((fun p => excess hL a F P p) '' T) ∧
      ∀ P', IsLabeling cls P' →
        minimaxExcess hL cls a F T ≤ sSup ((fun p => excess hL a F P' p) '' T) := by
  set A := {P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ | IsLabeling cls P}
  obtain ⟨P, hP, hmin⟩ := Set.exists_min_image A
    (fun P => sSup ((fun p => excess hL a F P p) '' T)) (labelings_finite cls)
    ⟨_, isLabeling_const_one cls⟩
  have h : minimaxExcess hL cls a F T = sSup ((fun p => excess hL a F P p) '' T) := by
    refine IsLeast.csInf_eq ⟨⟨P, hP, rfl⟩, ?_⟩
    rintro v ⟨P', hP', rfl⟩
    exact hmin P' hP'
  exact ⟨P, hP, h, fun P' hP' => h.le.trans (hmin P' hP')⟩

/-- **The minimum and the maximum are attained.** Let `L ≥ 2` and `a > 0`, and let `T` be a nonempty
compact set of coefficient vectors. For every choice of frames and either class there are a labeling
`P` and a point `p ∈ T` with `E(P, p) = min_P max_(q ∈ T) E(P, q)`, where `p` maximizes `E(P, ·)` on
`T`, and no labeling has a smaller maximum over `T`. The four sets of coefficients used above are
compact, and they are nonempty for `k ≥ 3`. -/
theorem minimax_attained {k L c d : ℕ} (hL : 2 ≤ L) (a : ℝ) (ha : 0 < a) :
    (∀ (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (cls : LabelClass)
      (T : Set (Fin k → ℝ)), IsCompact T → T.Nonempty →
      ∃ P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ, IsLabeling cls P ∧
        (∃ p ∈ T, excess hL a F P p = minimaxExcess hL cls a F T ∧
          ∀ q ∈ T, excess hL a F P q ≤ excess hL a F P p) ∧
        ∀ P' : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ, IsLabeling cls P' →
          ∃ q ∈ T, minimaxExcess hL cls a F T ≤ excess hL a F P' q) ∧
    ∀ T ∈ ({probVectors k, {fun _ => 1 / (k : ℝ)}, pairPoints k, firstMidpoints k} :
        Set (Set (Fin k → ℝ))), IsCompact T ∧ (3 ≤ k → T.Nonempty) := by
  refine ⟨fun F cls T hT hTne => ?_, fun T hT => ?_⟩
  · have hmax : ∀ P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ, ∃ p ∈ T,
        sSup ((fun p => excess hL a F P p) '' T) = excess hL a F P p ∧
        ∀ q ∈ T, excess hL a F P q ≤ excess hL a F P p := by
      intro P
      obtain ⟨p, hp, hpmax⟩ := hT.exists_isMaxOn hTne (continuous_excess hL ha F P).continuousOn
      refine ⟨p, hp, ?_, fun q hq => hpmax hq⟩
      refine IsGreatest.csSup_eq ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro v ⟨q, hq, rfl⟩
      exact hpmax hq
    obtain ⟨P, hP, hval, hle⟩ := exists_isMinOn_labeling hL cls a F T
    refine ⟨P, hP, ?_, fun P' hP' => ?_⟩
    · obtain ⟨p, hp, h1, h2⟩ := hmax P
      exact ⟨p, hp, by rw [hval, h1], h2⟩
    · obtain ⟨q, hq, h1, -⟩ := hmax P'
      exact ⟨q, hq, h1 ▸ hle P' hP'⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact ⟨isCompact_probVectors k, fun hk => ⟨_, uniform_probVector_mem (by omega)⟩⟩
    · exact ⟨isCompact_singleton, fun _ => Set.singleton_nonempty _⟩
    · exact ⟨isCompact_pairPoints k, fun hk =>
        (firstMidpoints_nonempty hk).mono (firstMidpoints_subset_pairPoints k)⟩
    · exact ⟨(firstMidpoints_finite k).isCompact, fun hk => firstMidpoints_nonempty hk⟩

end SharpLossBarrierAveragingAnyFixedNumberJointly
