/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Attained
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Asymptotics
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Reduction
import SharpLossBarrierAveragingAnyFixedNumberJointly.BatchPerm
import SharpLossBarrierAveragingAnyFixedNumberJointly.Diagonal
import SharpLossBarrierAveragingAnyFixedNumberJointly.Envelope
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Inner
import SharpLossBarrierAveragingAnyFixedNumberJointly.OpNorm
import SharpLossBarrierAveragingAnyFixedNumberJointly.Outer
import SharpLossBarrierAveragingAnyFixedNumberJointly.PairGap
import SharpLossBarrierAveragingAnyFixedNumberJointly.SpectralLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From matrices to losses

This file puts the matrix statements of Sections 1 and 3 together with the loss estimates of
Sections 4 to 8 of the written proof. `IsGood ρ δ F` says that the matrices of the labelings and
the region `gramRegion k d ρ` are within `δ` of each other in every hidden layer. For such frames
`abs_minimax_sub_envelope_le` compares the minimax value over any compact set of probability vectors
that contains the uniform one with `envelope k L ρ`. For all large `d`, `exists_good_event` shows
that all frames outside an event of probability at most `exp(-d³)` are of this kind with
`δ = O(√(log d / d))`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

/-- The two matrix statements for the frames `F` with error `δ`. First, for every labeling of either
class and every layer `j`, the matrix `S_j` is within `δ` of a matrix of the region. Second, for
any choice of one matrix of the region per layer, a single ordinary labeling, which is also a
signed one, is within `δ` of all of them. -/
structure IsGood {k L c d : ℕ} (ρ δ : ℝ)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) : Prop where
  /-- Every labeling is close to the region. -/
  outer : ∀ cls P, IsLabeling cls P → ∀ j, ∃ S' ∈ gramRegion k d ρ, ‖layerGram F P j - S'‖ ≤ δ
  /-- Every choice of matrices of the region is close to a labeling. -/
  inner : ∀ Q : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ, (∀ j, Q j ∈ gramRegion k d ρ) →
    ∃ P, (∀ cls, IsLabeling cls P) ∧ ∀ j, ‖layerGram F P j - Q j‖ ≤ δ

section Labels

theorem permMatrix_mem_labelMatrices {n : Type} [Fintype n] [DecidableEq n] (cls : LabelClass)
    (σ : Equiv.Perm n) : σ.permMatrix ℝ ∈ labelMatrices cls := by
  have h : ∀ x y, σ.permMatrix ℝ x y = if σ x = y then 1 else 0 := by
    intro x y
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  cases cls with
  | ordinary => exact ⟨σ, rfl⟩
  | signed =>
    refine ⟨fun x => ⟨σ x, ?_, fun y hy => ?_⟩, fun y => ⟨σ.symm y, ?_, fun x hx => ?_⟩,
      fun x y => ?_⟩
    · simp
    · by_contra hne
      exact hy (by simp only [h]; rw [ite_eq_right (Ne.symm hne)])
    · simp
    · by_contra hne
      refine hx ?_
      simp only [h]
      rw [ite_eq_right]
      intro hxy
      exact hne (by rw [← hxy, Equiv.symm_apply_apply])
    · rw [h]
      split_ifs <;> simp

variable {k L c d : ℕ} (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
  (π : Fin L → Fin k → Equiv.Perm (Fin c × Fin d))

/-- Permutations chosen layer by layer form one labeling of either class. -/
theorem isLabeling_layers (h0 : ∀ j i, i.val = 0 → π j i = 1) (cls : LabelClass) :
    IsLabeling cls fun i j => (π j i).permMatrix ℝ := by
  refine ⟨fun i j => permMatrix_mem_labelMatrices cls _, fun i j hi => ?_⟩
  simp only [h0 j i hi]
  exact Matrix.permMatrix_one

theorem layerGram_layers (j : Fin L) :
    layerGram F (fun i j => (π j i).permMatrix ℝ) j = permGram F (π j) j := by
  ext u v
  simp only [layerGram, permGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [relabeledFrames_permMatrix F _ u.1 j (π j u.1) rfl,
    relabeledFrames_permMatrix F _ v.1 j (π j v.1) rfl]

end Labels

/-- **Sections 1 and 3 together.** -/
theorem exists_good_event (k L : ℕ) (hk : 2 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ d : ℕ in atTop, ∃ G : Set (Fin k × Fin L × Fin (blockCount ρ d) →
      Matrix.orthogonalGroup (Fin d) ℝ), MeasurableSet G ∧
        ENNReal.ofReal (1 - Real.exp (-(d : ℝ) ^ 3)) ≤ haarStackLaw k L (blockCount ρ d) d G ∧
        ∀ F ∈ G, IsGood ρ (K * slack d) F := by
  obtain ⟨K, hK, hin⟩ := inner_bound k L hk hρ
  refine ⟨K + (1 + 2 / ρ) * (k + 1), by positivity, ?_⟩
  have hL : ∀ᶠ d : ℕ in atTop, (L : ℝ) ≤ d := by
    filter_upwards [eventually_ge_atTop L] with d hd
    exact_mod_cast hd
  filter_upwards [hin, outer_bound k L hk hρ, eventually_ge_atTop 2, hL] with d hin hout hd2 hdL
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  choose B₁ hB₁ hG₁ using hin
  choose B₂ hB₂ hG₂ using hout
  set μ := haarStackLaw k L (blockCount ρ d) d with hμ
  set B := ⋃ j : Fin L, (B₁ j ∪ B₂ j) with hB
  have hBm : μ.real B ≤ Real.exp (-(d : ℝ) ^ 3) := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun j _ => (measureReal_union_le _ _).trans
      (add_le_add (hB₁ j) (hB₂ j))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← two_mul]
    have h1 : (L : ℝ) * 2 ≤ Real.exp (2 * (d : ℝ) ^ 3) := by
      have h2 := Real.add_one_le_exp (2 * (d : ℝ) ^ 3)
      have h3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    calc (L : ℝ) * (2 * Real.exp (-(3 * (d : ℝ) ^ 3))) =
          L * 2 * Real.exp (-(3 * (d : ℝ) ^ 3)) := by ring
      _ ≤ Real.exp (2 * (d : ℝ) ^ 3) * Real.exp (-(3 * (d : ℝ) ^ 3)) := by gcongr
      _ = Real.exp (-(d : ℝ) ^ 3) := by rw [← Real.exp_add]; ring_nf
  refine ⟨(toMeasurable μ B)ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun F hF => ?_⟩
  · have h1 : μ.real (toMeasurable μ B)ᶜ = 1 - μ.real B := by
      rw [probReal_compl_eq_one_sub (measurableSet_toMeasurable _ _), measureReal_def,
        measure_toMeasurable, ← measureReal_def]
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def, h1]
    linarith
  · have hFB : F ∉ B := fun h => hF (subset_toMeasurable _ _ h)
    simp only [hB, Set.mem_iUnion, Set.mem_union, not_exists, not_or] at hFB
    have hs := slack_nonneg d
    have e1 : K * slack d ≤ (K + (1 + 2 / ρ) * (k + 1)) * slack d := by
      have : 0 ≤ (1 + 2 / ρ) * (k + 1) * slack d := by positivity
      linarith
    have e2 : (1 + 2 / ρ) * (k + 1) * slack d ≤ (K + (1 + 2 / ρ) * (k + 1)) * slack d := by
      have : 0 ≤ K * slack d := by positivity
      linarith
    refine ⟨fun cls P hP j => ?_, fun Q hQ => ?_⟩
    · obtain ⟨S', hS', h⟩ := hG₂ j F (hFB j).2 cls P hP
      exact ⟨S', hS', h.trans e2⟩
    · choose π h0 hπ using fun j => hG₁ j F (hFB j).1 (Q j) (hQ j)
      refine ⟨fun i j => (π j i).permMatrix ℝ, isLabeling_layers π h0, fun j => ?_⟩
      rw [layerGram_layers]
      exact (hπ j).trans e1

section Good

variable {k L c d : ℕ} {ρ δ a : ℝ}
  {F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ}

/-- Part 3 of the quantitative theorem for good frames. -/
theorem gramDist_le (hF : IsGood ρ δ F) (cls : LabelClass) (j : Fin L) :
    gramDist (matchedGrams cls F j) (gramRegion k d ρ) ≤ ENNReal.ofReal δ := by
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro S ⟨P, hP, rfl⟩
    obtain ⟨S', hS', h⟩ := hF.outer cls P hP j
    refine ⟨S', hS', ?_⟩
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal h
  · intro Q hQ
    obtain ⟨P, hP, h⟩ := hF.inner (fun _ => Q) fun _ => hQ
    refine ⟨layerGram F P j, layerGram_mem F (hP cls) j, ?_⟩
    rw [edist_comm, edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (h j)

theorem sum_sq_sqrt {p : Fin k → ℝ} (hp : p ∈ probVectors k) :
    ∑ i, Real.sqrt (p i) ^ 2 = 1 := by
  rw [← hp.2]
  exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hp.1 i)

/-- The excess loss of a labeling against the loss of nearby matrices of the region. -/
theorem abs_excess_sub_le (hL : 2 ≤ L) (ha : 0 < a) (hc : 1 ≤ c) (hd : 1 ≤ d) {cls : LabelClass}
    {P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ} (hP : IsLabeling cls P)
    {Q : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hQ : ∀ j, Q j ∈ gramRegion k d ρ)
    (hPQ : ∀ j, ‖layerGram F P j - Q j‖ ≤ δ) {p : Fin k → ℝ} (hp : p ∈ probVectors k) :
    |excess hL a F P p - meanLoss Q (fun i => Real.sqrt (p i))| ≤ 6 * L * a / c + 4 * L * δ := by
  have h1 := abs_excess_sub_meanLoss_le hL ha hc hd F hP hp
  have h2 := meanLoss_sub_le (S := layerGram F P) (S' := Q) (fun j => layerGram_posSemidef F P j)
    (fun j => layerGram_unitBlocks F hP hc j) (fun j => (hQ j).1.posSemidef) (fun j => (hQ j).2.1)
    (fun i => Real.sqrt (p i)) (sum_sq_sqrt hp) hd
  have h3 : ∑ j, ‖layerGram F P j - Q j‖ ≤ L * δ := by
    refine (Finset.sum_le_sum fun j _ => hPQ j).trans (le_of_eq ?_)
    simp
  refine (abs_sub_le _ (meanLoss (layerGram F P) fun i => Real.sqrt (p i)) _).trans ?_
  linarith

/-- The lower bound for the uniform average, from Section 6 and the restriction on the whole
determinant. -/
theorem envelope_le_meanLoss (hk : 2 ≤ k) (hL : 2 ≤ L) (hd : 1 ≤ d)
    {Q : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hQ : ∀ j, Q j ∈ gramRegion k d ρ) :
    envelope k L ρ ≤ meanLoss Q fun _ => Real.sqrt (1 / k) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hdet : ∀ j, -Real.log (Q j).det ≤ 2 * d * (k - 1) * ρ := by
    intro j
    have h1 := (hQ j).2.2 Finset.univ (by simpa using hk)
    have h2 : ((Q j).submatrix
        (fun x : {i : Fin k // i ∈ Finset.univ} × Fin d => ((x.1 : Fin k), x.2))
        (fun x : {i : Fin k // i ∈ Finset.univ} × Fin d => ((x.1 : Fin k), x.2))).det =
        (Q j).det := by
      let e : {i : Fin k // i ∈ Finset.univ} × Fin d ≃ Fin k × Fin d :=
        (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i).prodCongr (Equiv.refl _)
      exact Matrix.det_submatrix_equiv_self e (Q j)
    rw [h2, div_le_iff₀ (by positivity), Finset.card_univ, Fintype.card_fin] at h1
    linarith
  have h0 : ∀ j, 0 ≤ -Real.log (Q j).det := fun j => by
    have := log_det_le_trace (hQ j).1
    have ht : (Q j).trace = Fintype.card (Fin k × Fin d) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply]
      rw [Finset.sum_congr rfl fun x _ => ((hQ j).2.1 x.1 x.2 x.2).trans (Matrix.one_apply_eq _)]
      simp
    linarith
  set x := (∑ j, -Real.log (Q j).det) / (2 * d * (k - 1) * L) with hx
  have hx0 : 0 ≤ x := div_nonneg (Finset.sum_nonneg fun j _ => h0 j) (by positivity)
  have hxρ : x ≤ ρ := by
    rw [hx, div_le_iff₀ (by positivity)]
    refine (Finset.sum_le_sum fun j _ => hdet j).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  have hanti := (envelope_strictAntiOn hk hL).antitoneOn hx0 (hx0.trans hxρ) hxρ
  exact hanti.trans (meanLoss_uniform_lower hk (by omega) hd Q (fun j => (hQ j).1)
    fun j => (hQ j).2.1)

/-- A lower bound for the minimax value over a compact set `T` of coefficients: it is at least `v`
when every labeling has a point of `T` at which the excess loss is at least `v`. -/
theorem le_minimaxExcess (hL : 2 ≤ L) (ha : 0 < a) (cls : LabelClass) {T : Set (Fin k → ℝ)}
    (hT : IsCompact T) {v : ℝ} (h : ∀ P, IsLabeling cls P → ∃ p ∈ T, v ≤ excess hL a F P p) :
    v ≤ minimaxExcess hL cls a F T := by
  obtain ⟨p₀, hp₀, -⟩ := h _ (isLabeling_const_one cls)
  obtain ⟨P, hP, ⟨p, hp, he, hmax⟩, -⟩ := (minimax_attained hL a ha).1 F cls T hT ⟨p₀, hp₀⟩
  obtain ⟨q, hq, hv⟩ := h P hP
  rw [← he]
  exact hv.trans (hmax q hq)

theorem minimaxExcess_le (hL : 2 ≤ L) (cls : LabelClass) {T : Set (Fin k → ℝ)}
    (hT : T.Nonempty) {v : ℝ} {P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ}
    (hP : IsLabeling cls P) (h : ∀ p ∈ T, excess hL a F P p ≤ v) :
    minimaxExcess hL cls a F T ≤ v := by
  obtain ⟨-, -, -, hle⟩ := exists_isMinOn_labeling hL cls a F T
  refine (hle P hP).trans (csSup_le (hT.image _) ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

/-- Sections 6 and 7 for good frames: any compact set of probability vectors that contains the
uniform one has nearly the limiting value. -/
theorem abs_minimax_sub_envelope_le (hk : 2 ≤ k) (hL : 2 ≤ L) (ha : 0 < a) (hρ : 0 < ρ)
    (hc : 1 ≤ c) (hd : 1 ≤ d) (hF : IsGood ρ δ F) (cls : LabelClass) {T : Set (Fin k → ℝ)}
    (hT : IsCompact T) (hTp : T ⊆ probVectors k) (hTu : (fun _ => 1 / (k : ℝ)) ∈ T) :
    |minimaxExcess hL cls a F T - envelope k L ρ| ≤ 6 * L * a / c + 4 * L * δ + 1 / d := by
  have hd0 : (0 : ℝ) < 1 / d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨r, hr, hsum, hcost⟩ := exists_rates hk hL hρ.le hd
    obtain ⟨S, hS, hloss⟩ := exists_diagonal_gram hk hd r hr hsum
    obtain ⟨P, hP, hPS⟩ := hF.inner (fun _ => S) fun _ => hS
    rw [sub_le_iff_le_add]
    refine minimaxExcess_le hL cls ⟨_, hTu⟩ (hP cls) fun p hp => ?_
    have h1 := (abs_le.mp (abs_excess_sub_le hL ha hc hd (hP cls) (fun _ => hS) hPS (hTp hp))).2
    have h2 := hloss L p (hTp hp)
    linarith
  · have h : envelope k L ρ - (6 * L * a / c + 4 * L * δ) ≤ minimaxExcess hL cls a F T := by
      refine le_minimaxExcess hL ha cls hT fun P hP => ⟨_, hTu, ?_⟩
      choose Q hQ hPQ using hF.outer cls P hP
      have h1 := (abs_le.mp (abs_excess_sub_le hL ha hc hd hP hQ hPQ (hTp hTu))).1
      have h2 := envelope_le_meanLoss hk hL hd hQ
      linarith
    linarith

end Good

end SharpLossBarrierAveragingAnyFixedNumberJointly
