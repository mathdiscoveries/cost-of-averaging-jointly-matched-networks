/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.OpNorm
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Vertex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the averaged network to the deterministic loss

Equation (11) in Section 4 of the written proof: the normalized excess loss of the averaged network
is within `6 L a / c` of the deterministic loss `f_p` at the Gram matrices of the relabeled frames,
uniformly in the coefficients and in the relabeling.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

/-- The Gram matrix `S_j = [(H_j^i)ᵀ H_j^l / c]` of the relabeled frames in hidden layer `j`. -/
def layerGram {k L c d : ℕ} (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) (j : Fin L) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  Matrix.of fun x y =>
    ((relabeledFrames F P x.1 j).transpose * relabeledFrames F P y.1 j) x.2 y.2 / c

/-- The matrix `X_j = [w_1 H_j^1, …, w_k H_j^k]` of Section 4. -/
def stackFrames {k d : ℕ} {n : Type} (w : Fin k → ℝ) (H : Fin k → Matrix n (Fin d) ℝ) :
    Matrix n (Fin k × Fin d) ℝ :=
  Matrix.of fun x y => w y.1 * H y.1 x y.2

section Gram

variable {k L c d : ℕ} {cls : LabelClass}
  {P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ}

theorem layerGram_posSemidef (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) (j : Fin L) :
    (layerGram F P j).PosSemidef := by
  set X := stackFrames (fun _ => 1) fun i => relabeledFrames F P i j with hX
  have h : layerGram F P j = (c : ℝ)⁻¹ • (Xᴴ * X) := by
    ext x y
    rw [Matrix.smul_apply, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [layerGram, hX, stackFrames, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, one_mul, smul_eq_mul]
    rw [div_eq_inv_mul]
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self X).smul (by positivity)

theorem layerGram_unitBlocks (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (hP : IsLabeling cls P) (hc : 1 ≤ c) (j : Fin L) : UnitBlocks (layerGram F P j) := by
  intro i s t
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hc
  rw [layerGram, Matrix.of_apply, relabeledFrames_transpose_mul F hP, Matrix.smul_apply,
    smul_eq_mul, mul_div_cancel_left₀ _ hc0]

theorem layerGram_mem (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (hP : IsLabeling cls P) (j : Fin L) : layerGram F P j ∈ matchedGrams cls F j :=
  ⟨P, hP, rfl⟩

end Gram

section Average

variable {k L d : ℕ} {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] [Fintype n] in
theorem stackFrames_mul_blockColumn (w : Fin k → ℝ) (H : Fin k → Matrix n (Fin d) ℝ) :
    stackFrames w H * blockColumn w = ∑ i, w i ^ 2 • H i := by
  ext x t
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [stackFrames, blockColumn, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq n] [Fintype n] in
theorem stackFrames_mul_transpose (w : Fin k → ℝ) (H H' : Fin k → Matrix n (Fin d) ℝ) :
    stackFrames w H * (stackFrames w H').transpose =
      ∑ i, w i ^ 2 • (H i * (H' i).transpose) := by
  ext x t
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [stackFrames, Matrix.of_apply, Matrix.transpose_apply]
  ring

/-- The averaged hidden map in terms of the matrices `X_j`. -/
theorem hiddenMap_averageWeights (hL : 2 ≤ L) (c : ℕ) (g : ℝ) (w : Fin k → ℝ)
    (H : Fin k → Fin L → Matrix n (Fin d) ℝ) (D : Fin L → n → ℝ) (j : ℕ) (hj : j < L) :
    hiddenMap (averageWeights (fun i => w i ^ 2) fun i => frameWeights hL c g (H i)) D j hj =
      Matrix.diagonal (D ⟨j, hj⟩) * (stackFrames w (fun i => H i ⟨j, hj⟩) *
      chain (c : ℝ) (blockColumn w) j (fun l => stackFrames w fun i => H i (l.castLE hj.le))
        (fun i => D (i.castLE hj.le))) := by
  induction j with
  | zero =>
    rw [hiddenMap, chain, stackFrames_mul_blockColumn]
    rfl
  | succ j ih =>
    have h : (averageWeights (fun i => w i ^ 2) fun i => frameWeights hL c g (H i)).mid
        ⟨j, Nat.lt_sub_of_add_lt hj⟩ = (c : ℝ)⁻¹ • (stackFrames w (fun i => H i ⟨j + 1, hj⟩) *
          (stackFrames w (fun i => H i ⟨j, Nat.lt_of_succ_lt hj⟩)).transpose) := by
      rw [stackFrames_mul_transpose, Finset.smul_sum]
      change ∑ i, w i ^ 2 • ((c : ℝ)⁻¹ • (H i ⟨j + 1, hj⟩ *
        (H i ⟨j, Nat.lt_of_succ_lt hj⟩).transpose)) = _
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [hiddenMap, ih (Nat.lt_of_succ_lt hj), chain, h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rfl

/-- The masked product of the averaged weights, as displayed before the variance identity in
Section 4. -/
theorem maskedMap_averageWeights (hL : 2 ≤ L) (c : ℕ) (g : ℝ) (w : Fin k → ℝ)
    (H : Fin k → Fin L → Matrix n (Fin d) ℝ) (D : Fin L → n → ℝ) :
    maskedMap hL (averageWeights (fun i => w i ^ 2) fun i => frameWeights hL c g (H i)) D =
      g • ((blockColumn w).transpose *
        chain (c : ℝ) (blockColumn w) L (fun j => stackFrames w fun i => H i j) D) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  have h : (averageWeights (fun i => w i ^ 2) fun i => frameWeights hL c g (H i)).last =
      (g / c) • ((blockColumn w).transpose *
        (stackFrames w (fun i => H i (Fin.last m))).transpose) := by
    rw [← Matrix.transpose_mul, stackFrames_mul_blockColumn, Matrix.transpose_sum,
      Finset.smul_sum]
    change ∑ i, w i ^ 2 • ((g / c) • (H i (Fin.last m)).transpose) = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul]
    exact smul_comm _ _ _
  rw [maskedMap, hiddenMap_averageWeights, chain, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, div_eq_mul_inv, mul_smul, Matrix.mul_assoc]
  rfl

end Average

section Variance

variable {n κ ι : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ] [Fintype ι]
  [DecidableEq ι]

omit [DecidableEq n] [DecidableEq ι] [DecidableEq κ] in
theorem frobSq_mul_eq {c : ℝ} (X : Matrix n κ ℝ) (K : Matrix κ κ ℝ)
    (hX : X.transpose * X = c • K) (Y : Matrix κ ι ℝ) :
    frobSq (X * Y) = c * ∑ t, ∑ s, Y s t * (K * Y) s t := by
  have h1 : frobSq (X * Y) = ∑ t, ((X * Y).transpose * (X * Y)) t t := by
    rw [frobSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.transpose, hX, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  rfl

omit [DecidableEq n] [DecidableEq ι] in
theorem frobSq_mul_le_of_gram {c : ℝ} (hc : 0 ≤ c) (X : Matrix n κ ℝ) (K : Matrix κ κ ℝ)
    (hX : X.transpose * X = c • K) (hK : ‖K‖ ≤ 1) (Y : Matrix κ ι ℝ) :
    frobSq (X * Y) ≤ c * frobSq Y := by
  rw [frobSq_mul_eq X K hX Y]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have h1 : frobSq (K * Y) ≤ frobSq Y := by
    refine (frobSq_mul_le K Y).trans ?_
    exact mul_le_of_le_one_left (frobSq_nonneg Y) (pow_le_one₀ (norm_nonneg _) hK)
  have h2 : ∑ t, ∑ s, Y s t * (K * Y) s t ≤ ∑ t, ∑ s, (Y s t ^ 2 + (K * Y) s t ^ 2) / 2 :=
    Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => by
      nlinarith [sq_nonneg (Y s t - (K * Y) s t)]
  have h3 : ∑ t, ∑ s, (Y s t ^ 2 + (K * Y) s t ^ 2) / 2 = (frobSq Y + frobSq (K * Y)) / 2 := by
    rw [frobSq, frobSq, Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  linarith

omit [DecidableEq ι] in
/-- One centered factor of Section 4: averaging the mask of one layer splits off the mean and leaves
at most `a / c` times the squared norm. The matrix `G` is the point around which one centers. -/
theorem integral_frobSq_step_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (X : Matrix n κ ℝ)
    (K : Matrix κ κ ℝ) (hX : X.transpose * X = c • K) (hK : ‖K‖ ≤ 1)
    (hrow : ∀ l, ∑ s, X l s ^ 2 = 1) (Y G : Matrix κ ι ℝ) :
    ∫ x : n → ℝ, frobSq (c⁻¹ • (X.transpose * (Matrix.diagonal x * (X * Y))) - G)
      ∂(Measure.pi fun _ : n => maskLaw a) ≤ frobSq (K * Y - G) + a / c * frobSq Y := by
  have := isProbabilityMeasure_maskLaw ha
  have hmean : ∀ s t, ∑ l, c⁻¹ * (X l s * (X * Y) l t) = (K * Y) s t := by
    intro s t
    have h : (X.transpose * (X * Y)) s t = c * (K * Y) s t := by
      rw [← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    rw [Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply] at h
    rw [h, inv_mul_cancel_left₀ hc.ne']
  simp only [frobSq, Matrix.sub_apply, chain_step_apply]
  rw [integral_finsetSum _ fun s _ => integrable_layerLaw ha _]
  have h : ∀ s, ∫ x : n → ℝ, ∑ t, (∑ l, x l * (c⁻¹ * (X l s * (X * Y) l t)) - G s t) ^ 2
      ∂(Measure.pi fun _ : n => maskLaw a) =
      ∑ t, ((K * Y) s t - G s t) ^ 2 +
        a * (c⁻¹ ^ 2 * ∑ l, X l s ^ 2 * ∑ t, (X * Y) l t ^ 2) := by
    intro s
    rw [integral_finsetSum _ fun t _ => integrable_layerLaw ha _]
    have h1 : ∀ t, ∫ x : n → ℝ, (∑ l, x l * (c⁻¹ * (X l s * (X * Y) l t)) - G s t) ^ 2
        ∂(Measure.pi fun _ : n => maskLaw a) = ((K * Y) s t - G s t) ^ 2 +
          a * ∑ l, (c⁻¹ * (X l s * (X * Y) l t)) ^ 2 := by
      intro t
      have h2 : ∀ x : n → ℝ, (∑ l, x l * (c⁻¹ * (X l s * (X * Y) l t)) - G s t) ^ 2 =
          (∑ l, x l * (c⁻¹ * (X l s * (X * Y) l t))) ^ 2 -
          2 * G s t * (∑ l, x l * (c⁻¹ * (X l s * (X * Y) l t))) + G s t ^ 2 := fun x => by ring
      simp only [h2]
      rw [integral_add (integrable_layerLaw ha _) (integrable_layerLaw ha _),
        integral_sub (integrable_layerLaw ha _) (integrable_layerLaw ha _), integral_const_mul,
        integral_mask_sum_sq ha, integral_mask_sum ha, hmean, integral_const, probReal_univ,
        one_smul]
      ring
    simp only [h1, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => by ring
  simp only [h, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ s, ∑ l, X l s ^ 2 * ∑ t, (X * Y) l t ^ 2 = frobSq (X * Y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hrow l, one_mul]
  have h3 := frobSq_mul_le_of_gram hc.le X K hX hK Y
  rw [h2]
  have h4 : a * (c⁻¹ ^ 2 * frobSq (X * Y)) ≤ a / c * frobSq Y := by
    calc a * (c⁻¹ ^ 2 * frobSq (X * Y)) ≤ a * (c⁻¹ ^ 2 * (c * frobSq Y)) := by gcongr
      _ = a / c * frobSq Y := by field_simp
  have h5 : ∑ s, ∑ t, Y s t ^ 2 = frobSq Y := rfl
  rw [h5]
  exact add_le_add le_rfl h4

section Chain

variable {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (B : Matrix κ ι ℝ)

include ha hc

omit [DecidableEq κ] [Fintype ι] [DecidableEq ι] in
/-- The mean of the random product, `E Z_L ⋯ Z_1 A = K_L ⋯ K_1 A`. -/
theorem integral_chain_apply_gram (m : ℕ) (X : Fin m → Matrix n κ ℝ) (K : Fin m → Matrix κ κ ℝ)
    (hX : ∀ j, (X j).transpose * X j = c • K j) (s : κ) (t : ι) :
    ∫ D, chain c B m X D s t ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) =
      gramChain B m K s t := by
  have := isProbabilityMeasure_maskLaw ha
  induction m generalizing s t with
  | zero => simp [chain, gramChain]
  | succ m ih =>
    simp only [chain]
    rw [integral_masks_succ ha (fun x D => (c⁻¹ • ((X (Fin.last m)).transpose * (Matrix.diagonal x *
      (X (Fin.last m) * chain c B m (fun i => X i.castSucc) D)))) s t)]
    have hmean : ∀ Y : Matrix κ ι ℝ, ∑ l, c⁻¹ * (X (Fin.last m) l s * (X (Fin.last m) * Y) l t) =
        ∑ r, K (Fin.last m) s r * Y r t := by
      intro Y
      have h : ((X (Fin.last m)).transpose * (X (Fin.last m) * Y)) s t =
          c * (K (Fin.last m) * Y) s t := by
        rw [← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum]
      rw [Matrix.mul_apply] at h
      simp only [Matrix.transpose_apply] at h
      rw [h, inv_mul_cancel_left₀ hc.ne', Matrix.mul_apply]
    simp only [chain_step_apply, integral_mask_sum ha, hmean]
    rw [integral_finsetSum _ fun r _ => integrable_masks ha _, gramChain, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_const_mul, ih (fun i => X i.castSucc) (fun i => K i.castSucc) (fun j => hX _)]

omit [DecidableEq ι] in
/-- The variance bound of Section 4, with the second moment needed for its induction. -/
theorem integral_frobSq_chain_sub_le (m : ℕ) (X : Fin m → Matrix n κ ℝ)
    (K : Fin m → Matrix κ κ ℝ) (hX : ∀ j, (X j).transpose * X j = c • K j) (hK : ∀ j, ‖K j‖ ≤ 1)
    (hrow : ∀ j l, ∑ s, X j l s ^ 2 = 1) :
    ∫ D, frobSq (chain c B m X D) ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) ≤
      (1 + a / c) ^ m * frobSq B ∧
    ∫ D, frobSq (chain c B m X D - gramChain B m K)
      ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) ≤
      ((1 + a / c) ^ m - 1) * frobSq B := by
  have := isProbabilityMeasure_maskLaw ha
  have hac : 0 < a / c := div_pos ha hc
  induction m with
  | zero => simp [chain, gramChain, frobSq]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun i => X i.castSucc) (fun i => K i.castSucc) (fun j => hX _)
      (fun j => hK _) fun j => hrow _
    have key : ∀ (G : Matrix κ ι ℝ) (R : (Fin m → n → ℝ) → ℝ),
        (∀ D, frobSq (K (Fin.last m) * chain c B m (fun i => X i.castSucc) D - G) ≤ R D) →
        ∫ D, frobSq (chain c B (m + 1) X D - G)
          ∂(Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : n => maskLaw a) ≤
        ∫ D, R D ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) +
          a / c * ∫ D, frobSq (chain c B m (fun i => X i.castSucc) D)
            ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) := by
      intro G R hR
      simp only [chain]
      rw [integral_masks_succ ha (fun x D => frobSq (c⁻¹ • ((X (Fin.last m)).transpose *
        (Matrix.diagonal x * (X (Fin.last m) * chain c B m (fun i => X i.castSucc) D))) - G)),
        ← integral_const_mul, ← integral_add (integrable_masks ha _) (integrable_masks ha _)]
      refine integral_mono (integrable_masks ha _) (integrable_masks ha _) fun D => ?_
      refine (integral_frobSq_step_le ha hc _ _ (hX _) (hK _) (hrow _) _ G).trans ?_
      exact add_le_add (hR D) le_rfl
    have hcon : ∀ Y : Matrix κ ι ℝ, frobSq (K (Fin.last m) * Y) ≤ frobSq Y := fun Y =>
      (frobSq_mul_le _ Y).trans
        (mul_le_of_le_one_left (frobSq_nonneg Y) (pow_le_one₀ (norm_nonneg _) (hK _)))
    constructor
    · have h1 := key 0 (fun D => frobSq (chain c B m (fun i => X i.castSucc) D)) fun D => by
        rw [sub_zero]; exact hcon _
      simp only [sub_zero] at h1
      refine h1.trans ?_
      rw [pow_succ]
      nlinarith
    · have h1 := key (gramChain B (m + 1) K)
        (fun D => frobSq (chain c B m (fun i => X i.castSucc) D -
          gramChain B m fun i => K i.castSucc)) fun D => by
        rw [gramChain, ← Matrix.mul_sub]; exact hcon _
      refine h1.trans ?_
      rw [pow_succ]
      nlinarith

end Chain

end Variance

/-- The last step of (11): the squared norms are compared as polynomials in the output scale. -/
theorem loss_difference_le {d g x V f t : ℝ} (hd0 : 0 < d) (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hgpow : g * x = 1) (hV0 : 0 ≤ V) (hV1 : V ≤ (x - 1) * d) (hMf0 : 0 ≤ f) (hMf : f ≤ d)
    (htr : |t| ≤ d) :
    |g ^ 2 * f - 2 * g * t + d + g ^ 2 * V - d * (1 - g) - (f - 2 * t + d)| ≤
      6 * (1 - g) * d := by
  have hgV : g ^ 2 * V ≤ d * (1 - g) := by
    have h1 : g ^ 2 * V ≤ g ^ 2 * ((x - 1) * d) := by gcongr
    have h2 : g ^ 2 * ((x - 1) * d) = g * (1 - g) * d := by
      linear_combination (g * d) * hgpow
    have h3 : g * (1 - g) * d ≤ 1 * (1 - g) * d := by
      have : 0 ≤ 1 - g := by linarith
      gcongr
    linarith
  have hgV0 : 0 ≤ g ^ 2 * V := by positivity
  have hg' : 0 ≤ 1 - g := by linarith
  obtain ⟨t1, t2⟩ := abs_le.mp htr
  have e1 : (1 - g) * t ≤ (1 - g) * d := by gcongr
  have e2 : -((1 - g) * d) ≤ (1 - g) * t := by nlinarith
  have e3 : (1 - g ^ 2) * f ≤ 2 * (1 - g) * d := by
    have : 1 - g ^ 2 ≤ 2 * (1 - g) := by nlinarith [sq_nonneg (1 - g)]
    have h0 : 0 ≤ 2 * (1 - g) := by linarith
    exact mul_le_mul this hMf hMf0 h0
  have e4 : 0 ≤ (1 - g ^ 2) * f := by
    have : 0 ≤ 1 - g ^ 2 := by nlinarith
    positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- **Equation (11).** -/
theorem abs_excess_sub_meanLoss_le {k L c d : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) {cls : LabelClass}
    {P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ} (hP : IsLabeling cls P)
    {p : Fin k → ℝ} (hp : p ∈ probVectors k) :
    |excess hL a F P p - meanLoss (layerGram F P) (fun i => Real.sqrt (p i))| ≤ 6 * L * a / c := by
  have := isProbabilityMeasure_maskLaw ha
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hp0, hp1⟩ := hp
  set w : Fin k → ℝ := fun i => Real.sqrt (p i) with hw
  have hw2 : ∀ i, w i ^ 2 = p i := fun i => Real.sq_sqrt (hp0 i)
  have hw1 : ∑ i, w i ^ 2 = 1 := by simp only [hw2, hp1]
  have hpw : p = fun i => w i ^ 2 := by funext i; rw [hw2]
  set g := outputScale a c L with hg
  have hgpow : g * (1 + a / c) ^ L = 1 := by
    rw [hg, outputScale, ← mul_pow]
    have : (c : ℝ) / (c + a) * (1 + a / c) = 1 := by field_simp
    rw [this, one_pow]
  have hac : 0 < a / c := div_pos ha hc0
  have hpow1 : 1 ≤ (1 + a / c) ^ L := one_le_pow₀ (by linarith)
  have hg0 : 0 < g := by
    rw [hg, outputScale]; positivity
  have hg1 : g ≤ 1 := by nlinarith
  have hgL : 1 - g ≤ L * a / c := by
    have h1 := one_add_mul_le_pow (a := -(a / (c + a))) (by
      have : a / (c + a) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith) L
    have h2 : 1 + -(a / ((c : ℝ) + a)) = c / (c + a) := by field_simp; ring
    rw [h2] at h1
    have h3 : a / ((c : ℝ) + a) ≤ a / c := div_le_div_of_nonneg_left ha.le hc0 (by linarith)
    have h4 : (L : ℝ) * (a / (c + a)) ≤ L * (a / c) := by gcongr
    rw [mul_div_assoc]
    rw [hg, outputScale]
    linarith
  set S := layerGram F P with hS
  set A := blockColumn (d := d) w with hA
  set X : Fin L → Matrix (Fin c × Fin d) (Fin k × Fin d) ℝ := fun j =>
    stackFrames w fun i => relabeledFrames F P i j with hX
  set G := gramChain A L fun j => scaleGram w (S j) with hG
  have hXK : ∀ j, (X j).transpose * X j = (c : ℝ) • scaleGram w (S j) := by
    intro j
    ext x y
    simp only [hX, stackFrames, scaleGram, hS, layerGram, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    have : (c : ℝ) * (w x.1 * ((∑ l, relabeledFrames F P x.1 j l x.2 *
        relabeledFrames F P y.1 j l y.2) / c) * w y.1) = (∑ l, relabeledFrames F P x.1 j l x.2 *
        relabeledFrames F P y.1 j l y.2) * (w x.1 * w y.1) := by field_simp
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hK : ∀ j, ‖scaleGram w (S j)‖ ≤ 1 := fun j =>
    opNorm_scaleGram_le (layerGram_posSemidef F P j) (layerGram_unitBlocks F hP hc j) w hw1
  have hrow : ∀ j l, ∑ s, X j l s ^ 2 = 1 := by
    intro j l
    rw [Fintype.sum_prod_type]
    have : ∀ i, ∑ s, X j l (i, s) ^ 2 = w i ^ 2 := by
      intro i
      simp only [hX, stackFrames, Matrix.of_apply, mul_pow]
      rw [← Finset.mul_sum, relabeledFrames_row F hP, mul_one]
    simp only [this, hw1]
  have hAfrob : frobSq A = d := by
    have h := frobSq_mul_of_isometry (c := 1) A
      (by rw [hA, blockColumn_isometry w hw1, one_smul]) (1 : Matrix (Fin d) (Fin d) ℝ)
    rwa [Matrix.mul_one, one_mul, frobSq_one] at h
  obtain ⟨-, hvar⟩ := integral_frobSq_chain_sub_le ha hc0 A L X _ hXK hK hrow
  have hmean := integral_chain_apply_gram ha hc0 A L X _ hXK
  rw [← hG] at hvar
  rw [hAfrob] at hvar
  set M := meanMap S w with hM
  have hMG : M = A.transpose * G := rfl
  have hAT : ‖A.transpose‖ ≤ 1 := by rw [opNorm_transpose]; exact opNorm_blockColumn_le w hw1
  -- the variance after the final projection
  set V := ∫ D, frobSq (A.transpose * (chain (c : ℝ) A L X D - G))
    ∂(Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin c × Fin d => maskLaw a) with hV
  have hV0 : 0 ≤ V := integral_nonneg fun D => frobSq_nonneg _
  have hV1 : V ≤ ((1 + a / c) ^ L - 1) * d := by
    refine le_trans ?_ hvar
    refine integral_mono (integrable_masks ha _) (integrable_masks ha _) fun D => ?_
    exact (frobSq_mul_le _ _).trans
      (mul_le_of_le_one_left (frobSq_nonneg _) (pow_le_one₀ (norm_nonneg _) hAT))
  have hrisk : risk hL a (averageWeights p fun i => frameWeights hL c g (relabeledFrames F P i)) =
      frobSq (g • M - 1) + g ^ 2 * V := by
    rw [hpw]
    simp only [risk, maskedMap_averageWeights]
    have hcross : ∀ Q : Matrix (Fin d) (Fin d) ℝ, frobSq (g • Q - 1) = frobSq (g • M - 1) +
        g ^ 2 * frobSq (Q - M) + ∑ s, ∑ t, 2 * g * (g • M - 1) s t * (Q s t - M s t) := by
      intro Q
      simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall fun D => hcross _),
      integral_add (integrable_masks ha _) (integrable_masks ha _),
      integral_add (integrable_masks ha _) (integrable_masks ha _), integral_const,
      probReal_univ, one_smul, integral_const_mul]
    have hzero : ∫ D, ∑ s, ∑ t, 2 * g * (g • M - 1) s t *
        ((A.transpose * chain (c : ℝ) A L X D) s t - M s t)
        ∂(Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin c × Fin d => maskLaw a) = 0 := by
      rw [integral_finsetSum _ fun s _ => integrable_masks ha _]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [integral_finsetSum _ fun t _ => integrable_masks ha _]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [integral_const_mul, integral_sub (integrable_masks ha _) (integrable_masks ha _),
        integral_const, probReal_univ, one_smul]
      have : ∫ D, (A.transpose * chain (c : ℝ) A L X D) s t
          ∂(Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin c × Fin d => maskLaw a) =
          M s t := by
        simp only [Matrix.mul_apply]
        rw [integral_finsetSum _ fun r _ => integrable_masks ha _, hMG, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_const_mul, hmean]
      rw [this, sub_self, mul_zero]
    rw [hzero, add_zero]
    simp only [hV, hMG, Matrix.mul_sub]
    rfl
  have hMnorm : ‖M‖ ≤ 1 := opNorm_meanMap_le (layerGram_posSemidef F P)
    (layerGram_unitBlocks F hP hc) w hw1
  have hMf : frobSq M ≤ d := by
    refine (frobSq_le_card_mul M).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_of_le_one_right hd0.le (pow_le_one₀ (norm_nonneg _) hMnorm)
  have hMf0 := frobSq_nonneg M
  have htr : |∑ i, M i i| ≤ d := by
    have h1 : ∀ i, |M i i| ≤ 1 := by
      intro i
      have h2 := sum_sq_mulVec_le M (Pi.single i 1)
      have h3 : M i i ^ 2 ≤ ∑ r, (M *ᵥ Pi.single i 1) r ^ 2 := by
        have h4 := Finset.single_le_sum (f := fun r => (M *ᵥ Pi.single i 1) r ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        simpa using h4
      have h5 : ∑ j, (Pi.single i 1 : Fin d → ℝ) j ^ 2 = 1 := by
        simp [Pi.single_apply, ite_pow]
      rw [h5, mul_one] at h2
      rw [← sq_le_one_iff_abs_le_one]
      exact (h3.trans h2).trans (pow_le_one₀ (norm_nonneg _) hMnorm)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    simp
  have hloss : frobSq (1 - M) = frobSq M - 2 * ∑ i, M i i + d := by
    have h1 := frobSq_smul_sub_one 1 M
    have h2 : frobSq (1 - M) = frobSq ((1 : ℝ) • M - 1) := by
      simp only [frobSq, one_smul, Matrix.sub_apply]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    rw [h2, h1]; ring
  rw [excess, hrisk, meanLoss, ← hM, ← sub_div, abs_div, abs_of_pos hd0, div_le_iff₀ hd0,
    frobSq_smul_sub_one, hloss]
  refine (loss_difference_le hd0 hg0 hg1 hgpow hV0 hV1 hMf0 hMf htr).trans ?_
  have : 6 * (1 - g) ≤ 6 * L * a / c := by
    have : 6 * (L : ℝ) * a / c = 6 * (L * a / c) := by ring
    rw [this]; linarith
  gcongr

end SharpLossBarrierAveragingAnyFixedNumberJointly
