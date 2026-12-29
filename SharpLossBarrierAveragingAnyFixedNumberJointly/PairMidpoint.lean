/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Kernel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The loss at the midpoint of two models

Section 8 compares midpoints of pairs. This file restricts an average with two nonzero weights to
its two models, and bounds the loss at a midpoint from below when the two models are nearly
uncorrelated in every layer.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix

/-- The correlation block of models `a` and `b` in a Gram matrix. -/
def corrBlock {κ : Type} {d : ℕ} (S : Matrix (κ × Fin d) (κ × Fin d) ℝ) (a b : κ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun s t => S (a, s) (b, t)

section Restrict

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {d : ℕ}

/-- The induction behind `meanLoss_restrict`. -/
theorem gramChain_restrict {f : κ' → κ} (hf : Function.Injective f) {w : κ → ℝ}
    (hw : ∀ i, i ∉ Set.range f → w i = 0) {L : ℕ}
    (S : Fin L → Matrix (κ × Fin d) (κ × Fin d) ℝ) (a : κ') (s t : Fin d) :
    gramChain (blockColumn w) L (fun j => scaleGram w (S j)) (f a, s) t =
      gramChain (blockColumn (w ∘ f)) L
        (fun j => scaleGram (w ∘ f) ((S j).submatrix (Prod.map f id) (Prod.map f id)))
        (a, s) t := by
  induction L generalizing a s with
  | zero => simp [gramChain, blockColumn]
  | succ L ih =>
    rw [gramChain, gramChain, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    symm
    refine Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) fun i => ?_
    · refine Finset.sum_eq_zero fun u _ => ?_
      simp [scaleGram, hw i hi]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [ih]
      rfl

/-- The first reduction of Section 8: an average of two models only sees those two models. -/
theorem meanLoss_restrict {f : κ' → κ} (hf : Function.Injective f) {w : κ → ℝ}
    (hw : ∀ i, i ∉ Set.range f → w i = 0) {L : ℕ}
    (S : Fin L → Matrix (κ × Fin d) (κ × Fin d) ℝ) :
    meanLoss S w =
      meanLoss (fun j => (S j).submatrix (Prod.map f id) (Prod.map f id)) (w ∘ f) := by
  have h : meanMap S w =
      meanMap (fun j => (S j).submatrix (Prod.map f id) (Prod.map f id)) (w ∘ f) := by
    ext s t
    rw [meanMap, meanMap, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    symm
    refine Fintype.sum_of_injective f hf _ _ (fun i hi => ?_) fun i => ?_
    · refine Finset.sum_eq_zero fun u _ => ?_
      simp [blockColumn, hw i hi]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [gramChain_restrict hf hw]
      rfl
  rw [meanLoss, meanLoss, h]

end Restrict

section Norm

variable {d : ℕ}

/-- Used to add up the errors of the layers. -/
theorem sqrt_frobSq_add_le (X Y : Matrix (Fin d) (Fin d) ℝ) :
    Real.sqrt (frobSq (X + Y)) ≤ Real.sqrt (frobSq X) + Real.sqrt (frobSq Y) := by
  let f : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d × Fin d) := fun X =>
    WithLp.toLp 2 fun x => X x.1 x.2
  have h : ∀ X, Real.sqrt (frobSq X) = ‖f X‖ := fun X => by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp only [f, frobSq, Real.norm_eq_abs, sq_abs]
  have hadd : f (X + Y) = f X + f Y := by
    ext x
    simp [f]
  rw [h, h, h, hadd]
  exact norm_add_le _ _

/-- Used with `sqrt_frobSq_add_le` for the scaled terms of the chain. -/
theorem sqrt_frobSq_smul {c : ℝ} (hc : 0 ≤ c) (X : Matrix (Fin d) (Fin d) ℝ) :
    Real.sqrt (frobSq (c • X)) = c * Real.sqrt (frobSq X) := by
  have h : frobSq (c • X) = c ^ 2 * frobSq X := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

end Norm

section Midpoint

variable {d : ℕ}

/-- The part of the chain that belongs to one model. -/
def chainPart {L : ℕ} (S : Fin L → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (a : Fin 2) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun s t => gramChain (blockColumn fun _ => Real.sqrt (1 / 2)) L
    (fun j => scaleGram (fun _ => Real.sqrt (1 / 2)) (S j)) (a, s) t

/-- One layer of the chain at a midpoint. -/
theorem chainPart_succ {L : ℕ} (S : Fin (L + 1) → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)
    (hU : ∀ j, UnitBlocks (S j)) {a b : Fin 2} (hab : a ≠ b) :
    chainPart S a = (1 / 2 : ℝ) • (chainPart (fun j => S j.castSucc) a +
      corrBlock (S (Fin.last L)) a b * chainPart (fun j => S j.castSucc) b) := by
  have hc : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have hsum : ∀ g : Fin 2 → ℝ, ∑ l, g l = g a + g b := fun g => by
    rw [Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl | exact add_comm _ _
  ext s t
  have h1 : ∀ (l : Fin 2) (u : Fin d),
      scaleGram (fun _ => Real.sqrt (1 / 2)) (S (Fin.last L)) (a, s) (l, u) =
        1 / 2 * S (Fin.last L) (a, s) (l, u) := fun l u => by
    simp only [scaleGram, of_apply]
    rw [mul_right_comm, hc]
  simp only [chainPart, of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, corrBlock,
    smul_eq_mul]
  rw [gramChain, Matrix.mul_apply, Fintype.sum_prod_type, hsum]
  simp only [h1, hU (Fin.last L) a s, Matrix.one_apply, mul_assoc, ← Finset.mul_sum, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The telescoping that replaces the limit of the averaged map in Section 8. -/
theorem chainPart_error {L : ℕ} (S : Fin L → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)
    (hU : ∀ j, UnitBlocks (S j)) {β : Fin L → ℝ}
    (hβ : ∀ j a b, a ≠ b → Real.sqrt (frobSq (corrBlock (S j) a b)) ≤ β j)
    (hcon : ∀ j a b, a ≠ b → ∀ X : Matrix (Fin d) (Fin d) ℝ,
      frobSq (corrBlock (S j) a b * X) ≤ frobSq X) (a : Fin 2) :
    Real.sqrt (frobSq (chainPart S a - (Real.sqrt (1 / 2) * (1 / 2) ^ L) • 1)) ≤
      Real.sqrt (1 / 2) * (1 / 2 * ∑ j, β j) := by
  set c := Real.sqrt (1 / 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  induction L generalizing a with
  | zero =>
    have h : chainPart S a - (c * (1 / 2) ^ 0) • (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
      ext s t
      simp [chainPart, gramChain, blockColumn, Matrix.one_apply, hc]
    rw [h]
    simp [frobSq]
  | succ L ih =>
    obtain ⟨b, hba⟩ : ∃ b : Fin 2, b ≠ a := exists_ne a
    have hab := hba.symm
    have iha := ih (fun j => S j.castSucc) (fun j => hU j.castSucc) (fun j => hβ j.castSucc)
      (fun j => hcon j.castSucc)
    set z : ℝ := c * (1 / 2) ^ L with hz
    set Va := chainPart (fun j => S j.castSucc) a with hVa
    set Vb := chainPart (fun j => S j.castSucc) b with hVb
    set B := corrBlock (S (Fin.last L)) a b with hB
    have h1 : chainPart S a - (c * (1 / 2) ^ (L + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        (1 / 2 : ℝ) • ((Va - z • 1) + (B * (Vb - z • 1) + z • B)) := by
      rw [chainPart_succ S hU hab, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hz, pow_succ]
      module
    have hz0 : 0 ≤ z := by positivity
    have hzc : z ≤ c := mul_le_of_le_one_right hc0 (pow_le_one₀ (by norm_num) (by norm_num))
    have h2 := sqrt_frobSq_add_le (Va - z • 1) (B * (Vb - z • 1) + z • B)
    have h3 := sqrt_frobSq_add_le (B * (Vb - z • 1)) (z • B)
    have h4 := Real.sqrt_le_sqrt (hcon (Fin.last L) a b hab (Vb - z • 1))
    have h5 : Real.sqrt (frobSq (z • B)) ≤ c * β (Fin.last L) := by
      rw [sqrt_frobSq_smul hz0]
      exact mul_le_mul hzc (hβ _ a b hab) (Real.sqrt_nonneg _) hc0
    have h6 := iha a
    have h7 := iha b
    rw [h1, sqrt_frobSq_smul (by norm_num), Fin.sum_univ_castSucc]
    linarith

/-- The value that Section 8 gets for uncorrelated models, as a lower bound with an explicit
error. -/
theorem midpoint_loss_ge {L : ℕ} (hd : 1 ≤ d)
    (S : Fin L → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (hU : ∀ j, UnitBlocks (S j)) {τ : ℝ}
    (hβ : ∀ j a b, a ≠ b → Real.sqrt (frobSq (corrBlock (S j) a b)) ≤ Real.sqrt d * τ)
    (hcon : ∀ j a b, a ≠ b → ∀ X : Matrix (Fin d) (Fin d) ℝ,
      frobSq (corrBlock (S j) a b * X) ≤ frobSq X)
    (hτ : L * τ / 2 ≤ 1 - (1 / 2) ^ L) :
    (1 - (1 / 2) ^ L - L * τ / 2) ^ 2 ≤ meanLoss S fun _ => Real.sqrt (1 / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set c := Real.sqrt (1 / 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hcc : c * c = 1 / 2 := Real.mul_self_sqrt (by norm_num)
  have herr := chainPart_error S hU hβ hcon
  rw [← hc] at herr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at herr
  have hM : meanMap S (fun _ => c) = c • (chainPart S 0 + chainPart S 1) := by
    ext s t
    rw [meanMap, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [blockColumn, chainPart, hc, mul_add]
  set z : ℝ := c * (1 / 2) ^ L with hz
  set M := meanMap S fun _ => c with hMdef
  have h1 : (1 - (1 / 2 : ℝ) ^ L) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (1 - M) + c • ((chainPart S 0 - z • 1) + (chainPart S 1 - z • 1)) := by
    have h2 : c * z + c * z = (1 / 2) ^ L := by
      rw [hz]; linear_combination (2 * (1 / 2) ^ L) * hcc
    rw [hM, ← h2]
    module
  have h3 := sqrt_frobSq_add_le (1 - M) (c • ((chainPart S 0 - z • 1) + (chainPart S 1 - z • 1)))
  rw [← h1, sqrt_frobSq_smul hc0, sqrt_frobSq_smul (sub_nonneg.mpr
    (pow_le_one₀ (by norm_num) (by norm_num)))] at h3
  have h4 := sqrt_frobSq_add_le (chainPart S 0 - z • 1) (chainPart S 1 - z • 1)
  have h5 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add (herr 0) (herr 1))) hc0
  have h6 : c * (c * (1 / 2 * (L * (Real.sqrt d * τ))) + c * (1 / 2 * (L * (Real.sqrt d * τ)))) =
      Real.sqrt d * (L * τ / 2) := by
    linear_combination (L * (Real.sqrt d * τ)) * hcc
  have h7 : frobSq (1 : Matrix (Fin d) (Fin d) ℝ) = d := by
    simp [frobSq, Matrix.one_apply]
  rw [h6] at h5
  rw [h7] at h3
  have h8 : Real.sqrt d * (1 - (1 / 2) ^ L - L * τ / 2) ≤ Real.sqrt (frobSq (1 - M)) := by linarith
  have h9 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hτ)) h8 2
  have h10 : 0 ≤ frobSq (1 - M) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hd0.le, Real.sq_sqrt h10] at h9
  rw [meanLoss, le_div_iff₀ hd0]
  linarith

end Midpoint

end SharpLossBarrierAveragingAnyFixedNumberJointly
