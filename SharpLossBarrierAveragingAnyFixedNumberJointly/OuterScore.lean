/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.LogDet
public import SharpLossBarrierAveragingAnyFixedNumberJointly.OuterPack
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Reduction
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From rare packings to the determinant constraints

The deterministic half of Section 1 of the written proof: when the high tuples of a test contain no
large packing, the averaged score of every signed matching is bounded, and evaluating the test at
the observed Gram matrix bounds its determinants. A small shrinkage then lands in the region.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix
open scoped Matrix.Norms.L2Operator

/-- A relabeling moves the rows by an injective map and multiplies them by signs. -/
theorem exists_signed_map {n : Type} [Fintype n] [DecidableEq n] {cls : LabelClass}
    {P : Matrix n n ℝ} (hP : P ∈ labelMatrices cls) :
    ∃ (σ : n → n) (e : n → Bool), Function.Injective σ ∧
      ∀ x z, P x z = if z = σ x then boolSign (e x) else 0 := by
  choose σ e he hz using labelMatrices_row hP
  have h1 : P * P.transpose = 1 := mul_eq_one_comm.mp (labelMatrices_transpose_mul hP)
  refine ⟨σ, fun x => decide (e x = 1), fun x y hxy => ?_, fun x z => ?_⟩
  · by_contra hne
    have h2 := congrFun (congrFun h1 x) y
    rw [Matrix.one_apply_ne hne, Matrix.mul_apply] at h2
    simp only [Matrix.transpose_apply, hz, hxy, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h2
    have h3 := he x
    have h4 := he y
    rcases mul_eq_zero.mp h2 with h | h
    · rw [h] at h3; norm_num at h3
    · rw [h] at h4; norm_num at h4
  · rw [hz]
    split_ifs with h
    · rcases mul_self_eq_one_iff.mp ((sq _).symm.trans (he x)) with h1 | h1 <;> simp [boolSign, h1]
    · rfl

section Score

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- The size of the score on sphere tuples, from the lower bound of the test. -/
theorem score_le {V : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hV : V.PosDef) {b : ℝ} (hb : 0 < b)
    (hb1 : b ≤ 1) (hVb : (V - b • (1 : Matrix (κ × Fin d) (κ × Fin d) ℝ)).PosSemidef)
    {z : κ → Fin d → ℝ} (hz : ∀ i, ∑ s, z i s ^ 2 = d) :
    score V z ≤ Fintype.card κ * d / b := by
  have h1 : -Real.log V.det ≤ Fintype.card κ * d / b := by
    have h2 := log_det_le_tangent hV Matrix.PosDef.one
    rw [Matrix.det_one, Real.log_one, Matrix.mul_one] at h2
    have h3 : V⁻¹.trace ≤ ∑ _u : κ × Fin d, 1 / b :=
      Finset.sum_le_sum fun u _ => (le_abs_self _).trans (abs_inv_apply_le hV hb hVb u u)
    have h4 : ∑ _u : κ × Fin d, 1 / b = Fintype.card κ * d / b := by
      simp [Fintype.card_prod]; ring
    have h5 : (0 : ℝ) ≤ Fintype.card (κ × Fin d) := Nat.cast_nonneg _
    linarith
  have h6 : ∑ u : κ × Fin d, ∑ v : κ × Fin d, z u.1 u.2 * (1 - V⁻¹) u v * z v.1 v.2 ≤
      Fintype.card κ * d := by
    set x : κ × Fin d → ℝ := fun u => z u.1 u.2 with hx
    have h7 := hV.inv.posSemidef.dotProduct_mulVec_nonneg x
    have h8 : ∑ u : κ × Fin d, ∑ v : κ × Fin d, z u.1 u.2 * (1 - V⁻¹) u v * z v.1 v.2 =
        x ⬝ᵥ x - x ⬝ᵥ (V⁻¹ *ᵥ x) := by
      rw [← dotProduct_sub]
      conv_rhs => rw [← Matrix.one_mulVec x, Matrix.mulVec_mulVec, Matrix.mul_one,
        ← Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have h9 : x ⬝ᵥ x = Fintype.card κ * d := by
      rw [dotProduct, Fintype.sum_prod_type]
      simp only [hx, ← sq, hz]
      simp
    rw [star_trivial] at h7
    rw [h8, h9]
    linarith
  have h10 : (Fintype.card κ * d : ℝ) ≤ Fintype.card κ * d / b := by
    rw [le_div_iff₀ hb]
    exact mul_le_of_le_one_right (by positivity) hb1
  rw [score]
  linarith

end Score

section Average

variable {k L c d : ℕ} {cls : LabelClass}
  {P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ}

/-- The average of the score over the tuples of a matching is a linear function of its Gram
matrix. -/
theorem sum_score (hc : 1 ≤ c) (hd : 1 ≤ d)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin L) (A : Finset (Fin k))
    (V : Matrix ({i // i ∈ A} × Fin d) ({i // i ∈ A} × Fin d) ℝ)
    (z : Fin c × Fin d → {i // i ∈ A} → Fin d → ℝ)
    (hz : ∀ x i s, z x i s = Real.sqrt d * relabeledFrames F P i.1 j x s) :
    ∑ x, score V (z x) = c * d * (-Real.log V.det / 2 +
      ((1 - V⁻¹) * subGram A (layerGram F P j)).trace / 2) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ u v : {i // i ∈ A} × Fin d, ∑ x, z x u.1 u.2 * z x v.1 v.2 =
      c * d * subGram A (layerGram F P j) v u := by
    intro u v
    simp only [hz, subGram, layerGram, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    rw [mul_div_assoc', mul_comm (c : ℝ) d, mul_assoc, mul_div_assoc,
      mul_div_cancel_left₀ _ hc0.ne',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    linear_combination (relabeledFrames F P u.1.1 j x u.2 * relabeledFrames F P v.1.1 j x v.2) *
      Real.mul_self_sqrt hd0.le
  simp only [score, Finset.sum_add_distrib, ← Finset.sum_div]
  have h2 : ∑ x, ∑ u : {i // i ∈ A} × Fin d, ∑ v : {i // i ∈ A} × Fin d,
      z x u.1 u.2 * (1 - V⁻¹) u v * z x v.1 v.2 =
      c * d * ((1 - V⁻¹) * subGram A (layerGram F P j)).trace := by
    rw [Finset.sum_comm, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    calc ∑ x, z x u.1 u.2 * (1 - V⁻¹) u v * z x v.1 v.2 =
        (1 - V⁻¹) u v * ∑ x, z x u.1 u.2 * z x v.1 v.2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by rw [h1]; ring
  rw [h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Inequality (3) of Section 1 followed by the evaluation of the test at the observed matrix. -/
theorem neg_log_det_le_of_not_hasPacking (hc : 1 ≤ c) (hd : 1 ≤ d)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (hP : IsLabeling cls P)
    (j : Fin L) (A : Finset (Fin k)) (i₀ : {i // i ∈ A})
    {V : Matrix ({i // i ∈ A} × Fin d) ({i // i ∈ A} × Fin d) ℝ} (hV : V.PosDef)
    (hV1 : UnitBlocks V) {b δ θ : ℝ} (hb : 0 < b) (hb2 : b ≤ 1 / 2) (hθ : 0 ≤ θ)
    (hVb : (V - b • (1 : Matrix ({i // i ∈ A} × Fin d) ({i // i ∈ A} × Fin d) ℝ)).PosSemidef)
    (hE : ∀ u v, |((1 - b) • subGram A (layerGram F P j) +
      b • (1 : Matrix ({i // i ∈ A} × Fin d) ({i // i ∈ A} × Fin d) ℝ)) u v - V u v| ≤ δ)
    {M : ℕ} (hpack : ¬ HasPacking (fun i : {i // i ∈ A} => i.1) j i₀ {z | θ < score V z} M F) :
    -Real.log ((1 - b) • subGram A (layerGram F P j) + b • (1 : Matrix _ _ ℝ)).det ≤
      2 * θ + 2 * (M * (A.card : ℝ) ^ 2 * d / (b * c)) +
        3 * ((A.card * d : ℝ) ^ 2 * (δ / b)) := by
  classical
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hS := layerGram_posSemidef F P j
  have hU := layerGram_unitBlocks F hP hc j
  have hSA : (subGram A (layerGram F P j)).PosSemidef := hS.submatrix _
  have hSA1 : ∀ u, subGram A (layerGram F P j) u u = 1 := fun u => by
    rw [subGram, Matrix.submatrix_apply, hU, Matrix.one_apply_eq]
  choose σ e hσ hPe using fun i => exists_signed_map (hP.1 i j)
  let τ : Fin c × Fin d → RowChoice {i // i ∈ A} c d := fun x i => (σ i.1 x, e i.1 x)
  let z : Fin c × Fin d → {i // i ∈ A} → Fin d → ℝ := fun x =>
    chosenRows (fun i : {i // i ∈ A} => i.1) j (τ x) F
  have hz : ∀ x i s, z x i s = Real.sqrt d * relabeledFrames F P i.1 j x s := by
    intro x i s
    have h1 : relabeledFrames F P i.1 j x s = boolSign (e i.1 x) * frame F i.1 j (σ i.1 x) s := by
      rw [relabeledFrames, Matrix.mul_apply]
      simp [hPe]
    rw [h1]
    simp only [z, τ, chosenRows, signedRow, frame, Matrix.of_apply]
    ring
  have hznorm : ∀ x i, ∑ s, z x i s ^ 2 = d := by
    intro x i
    simp only [hz, mul_pow]
    rw [← Finset.mul_sum, relabeledFrames_row F hP, Real.sq_sqrt hd0.le, mul_one]
  let high : Finset (Fin c × Fin d) := Finset.univ.filter fun x => θ < score V (z x)
  have hhigh : high.card ≤ M * (A.card * d) := by
    have h := card_le_of_not_hasPacking (fun i : {i // i ∈ A} => i.1) j i₀ {z | θ < score V z} M F
      τ (fun i => hσ i.1) high (fun x hx => (Finset.mem_filter.mp hx).2) hpack
    rwa [Fintype.card_coe] at h
  have hmax : ∀ x, score V (z x) ≤ A.card * d / b := fun x => by
    have h := score_le hV hb (by linarith) hVb (hznorm x)
    rwa [Fintype.card_coe] at h
  have hsum : ∑ x, score V (z x) ≤ c * d * θ + high.card * (A.card * d / b) := by
    have h1 : ∀ x, score V (z x) ≤ θ + if x ∈ high then (A.card * d / b : ℝ) else 0 := by
      intro x
      by_cases hx : x ∈ high
      · rw [ite_eq_left hx]; linarith [hmax x]
      · rw [ite_eq_right hx, add_zero]
        by_contra h
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h⟩)
    refine (Finset.sum_le_sum fun x _ => h1 x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simp
  rw [sum_score hc hd F j A V z hz] at hsum
  have h2 : -Real.log V.det + ((1 - V⁻¹) * subGram A (layerGram F P j)).trace ≤
      2 * θ + 2 * (M * (A.card : ℝ) ^ 2 * d / (b * c)) := by
    have h3 : (high.card : ℝ) ≤ M * (A.card * d) := by exact_mod_cast hhigh
    have h4 : (high.card : ℝ) * (A.card * d / b) ≤ M * (A.card * d) * (A.card * d / b) := by
      gcongr
    have h5 : (c * d : ℝ) * (2 * (M * (A.card : ℝ) ^ 2 * d / (b * c))) =
        2 * (M * (A.card * d) * (A.card * d / b)) := by field_simp
    have hcd : (0 : ℝ) < c * d := by positivity
    refine le_of_mul_le_mul_left ?_ hcd
    rw [mul_add _ (2 * θ), h5]
    linarith
  have h6 := neg_log_det_le_of_test hSA hSA1 hV (fun u => by rw [hV1, Matrix.one_apply_eq]) hb hb2
    hVb hE
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h6
  push_cast at h6
  linarith

end Average

section Shrink

variable {k d : ℕ}

theorem subGram_add_one (A : Finset (Fin k)) (S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ)
    (x y : ℝ) : subGram A (x • S + y • (1 : Matrix _ _ ℝ)) = x • subGram A S + y • 1 := by
  have h : Function.Injective fun x : {i // i ∈ A} × Fin d => ((x.1 : Fin k), x.2) := by
    rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨b, hb⟩, t⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  rw [subGram, Matrix.submatrix_add, Matrix.submatrix_smul, Matrix.submatrix_smul,
    Pi.add_apply, Pi.add_apply]
  simp only [Pi.smul_apply]
  rw [Matrix.submatrix_one _ h]
  rfl

theorem opNorm_le_models (hk : 1 ≤ k) {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ}
    (hS : S.PosSemidef) (hU : UnitBlocks S) : ‖S‖ ≤ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hw : ∑ _i : Fin k, Real.sqrt (1 / k) ^ 2 = 1 := by
    simp only [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / k by positivity)]
    simp [hk0.ne']
  have h := opNorm_scaleGram_le hS hU _ hw
  have h1 : S = (k : ℝ) • scaleGram (fun _ => Real.sqrt (1 / k)) S := by
    ext x y
    rw [Matrix.smul_apply, scaleGram, Matrix.of_apply, smul_eq_mul]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 / k by positivity)
    have h2 : (k : ℝ) * (1 / k) = 1 := by field_simp
    linear_combination (-(k : ℝ) * S x y) * this - S x y * h2
  rw [h1, norm_smul, Real.norm_of_nonneg hk0.le]
  exact mul_le_of_le_one_right hk0.le h

theorem opNorm_sub_one_le (hk : 1 ≤ k) {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ}
    (hS : S.PosSemidef) (hU : UnitBlocks S) : ‖S - 1‖ ≤ k + 1 := by
  refine (norm_sub_le _ _).trans (add_le_add (opNorm_le_models hk hS hU) ?_)
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp

/-- The shrinkage toward the identity that ends Section 1. -/
theorem exists_gramRegion_near (hk : 1 ≤ k) (hd : 1 ≤ d)
    {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hS : S.PosSemidef) (hU : UnitBlocks S)
    {ρ b : ℝ} (hρ : 0 < ρ) (hb : 0 < b) (hb1 : b ≤ 1 / 2)
    (h : ∀ A : Finset (Fin k), 2 ≤ A.card →
      -Real.log ((1 - b) • subGram A S + b • (1 : Matrix _ _ ℝ)).det ≤
        2 * d * ((A.card - 1) * ρ + 2 * b)) :
    ∃ S' ∈ gramRegion k d ρ, ‖S - S'‖ ≤ (1 + 2 / ρ) * (k + 1) * b := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set T := (1 - b) • S + b • (1 : Matrix _ _ ℝ) with hT
  have hTpd : T.PosDef := Matrix.PosDef.posSemidef_add (hS.smul (by linarith))
    (Matrix.PosDef.one.smul hb)
  set t := ρ / (ρ + 2 * b) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨1 + t • (T - 1), ⟨posDef_shrink hTpd ht0 ht1, fun i s s' => ?_, fun A hA => ?_⟩, ?_⟩
  · have h1 : T (i, s) (i, s') = (1 : Matrix (Fin d) (Fin d) ℝ) s s' := by
      simp only [hT, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU i s s', Matrix.one_apply,
        Prod.mk.injEq, true_and]
      ring
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, h1, Matrix.one_apply,
      Prod.mk.injEq, true_and, smul_eq_mul]
    ring
  · change -Real.log (subGram A (1 + t • (T - 1))).det / (2 * d) ≤ _
    have h1 : subGram A (1 + t • (T - 1)) = 1 + t • (subGram A T - 1) := by
      have h2 : (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) + t • (T - 1) =
          t • T + (1 - t) • 1 := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [h2, subGram_add_one, smul_sub, sub_smul, one_smul]; abel
    have hApd : (subGram A T).PosDef := by
      rw [hT, subGram_add_one]
      exact Matrix.PosDef.posSemidef_add ((hS.submatrix _).smul (by linarith))
        (Matrix.PosDef.one.smul hb)
    have h3 := log_det_shrink hApd ht0 ht1
    have h4 := h A hA
    rw [← subGram_add_one, ← hT] at h4
    have h5 : (1 : ℝ) ≤ A.card - 1 := by
      have : (2 : ℝ) ≤ A.card := by exact_mod_cast hA
      linarith
    rw [h1, div_le_iff₀ (by positivity)]
    calc -Real.log (1 + t • (subGram A T - 1)).det ≤ t * -Real.log (subGram A T).det := by
          linarith
      _ ≤ t * (2 * d * ((A.card - 1) * ρ + 2 * b)) := by gcongr
      _ ≤ t * (2 * d * ((A.card - 1) * (ρ + 2 * b))) := by
          have : 2 * b ≤ (A.card - 1) * (2 * b) := le_mul_of_one_le_left (by positivity) h5
          gcongr
          linarith
      _ = (A.card - 1) * ρ * (2 * d) := by
          rw [ht]; field_simp
  · have h1 : S - (1 + t • (T - 1)) = (1 - t * (1 - b)) • (S - 1) := by
      rw [hT]
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h2 : 0 ≤ 1 - t * (1 - b) := by nlinarith
    have h3 : 1 - t * (1 - b) ≤ (1 + 2 / ρ) * b := by
      have h4 : 1 - t ≤ 2 / ρ * b := by
        have h5 : 1 - t = 2 * b / (ρ + 2 * b) := by rw [ht]; field_simp; ring
        rw [h5, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hρ (by linarith)
      nlinarith
    rw [h1, norm_smul, Real.norm_of_nonneg h2]
    calc (1 - t * (1 - b)) * ‖S - 1‖ ≤ (1 + 2 / ρ) * b * (k + 1) :=
          mul_le_mul h3 (opNorm_sub_one_le hk hS hU) (norm_nonneg _) (by positivity)
      _ = _ := by ring

end Shrink

end SharpLossBarrierAveragingAnyFixedNumberJointly
