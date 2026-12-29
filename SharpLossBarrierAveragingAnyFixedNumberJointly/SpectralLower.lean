/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.SpectralChain
public import SharpLossBarrierAveragingAnyFixedNumberJointly.SpectralEigen
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Rate
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Envelope
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower bound for uniform averages in any dimension

This file joins the cost of one layer with the singular values of the chain. The result is the
lower bound of Section 6 at finite dimension `d`: the loss of the uniform average is at least the
average of `d` costs whose rates have a mean bounded by the determinants of the Gram matrices.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix InnerProductSpace

variable {k d : ℕ}

/-- The embedding of the source space is an isometry, because the weights of an average add up
to one. -/
theorem blockColumn_transpose_mul {κ : Type} [Fintype κ] {w : κ → ℝ} (hw : ∑ i, w i ^ 2 = 1) :
    (blockColumn (d := d) w).transpose * blockColumn (d := d) w = 1 := by
  ext s t
  simp only [mul_apply, transpose_apply, blockColumn, of_apply, Fintype.sum_prod_type]
  rcases eq_or_ne s t with rfl | h
  · simp [← hw, sq]
  · simp [h, h.symm]

/-- The compression matrix of Section 5 for uniform weights is `S / k`. -/
theorem scaleGram_uniform (S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) :
    scaleGram (fun _ => Real.sqrt (1 / k)) S = (1 / (k : ℝ)) • S := by
  ext x y
  simp only [scaleGram, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]

/-- The rate as a function of an eigenvalue, with the constants separated. -/
theorem rate_eq_log (hk : 2 ≤ k) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    2 * ((k : ℝ) - 1) * rate k u =
      -(k * Real.log k + Real.log u + (k - 1) * Real.log ((1 - u) / (k - 1))) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (1 - u) / (k - 1) ≠ 0 := div_ne_zero (by linarith) hk1
  rw [rate, mul_div_assoc, Real.log_mul hk0 h0.ne', Real.log_mul hk0 h2]
  field_simp
  ring

/-- Inequality (14) of Section 5, in one layer and for any two orthonormal families. The rate is
cut off at `1/k`, where it vanishes, so that no lower bound on the diagonal entries is needed. -/
theorem layer_cost (hk : 2 ≤ k) {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hS : S.PosDef)
    (hU : UnitBlocks S) {p q : Fin d → EuclideanSpace ℝ (Fin k × Fin d)} (hp : Orthonormal ℝ p)
    (hq : Orthonormal ℝ q) :
    (∀ a, ⟪q a, Matrix.toEuclideanLin ((1 / (k : ℝ)) • S) (p a)⟫_ℝ < 1) ∧
      ∑ a, rate k (max (1 / (k : ℝ)) ⟪q a, Matrix.toEuclideanLin ((1 / (k : ℝ)) • S) (p a)⟫_ℝ) ≤
        -Real.log S.det / (2 * (k - 1)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set K := (1 / (k : ℝ)) • S with hKdef
  have hK : K.PosDef := hS.smul (by positivity)
  have hKb : ∀ b s t, K (b, s) (b, t) = 1 / (k : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) s t :=
    fun b s t => by rw [hKdef, Matrix.smul_apply, smul_eq_mul, hU b s t]
  have hcard : Fintype.card (Fin k × Fin d) = d + (k - 1) * d := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    simp
    ring
  obtain ⟨e⟩ := exists_eigenSplit hK hcard
  obtain ⟨htop, hcost⟩ := leading_eigen_cost hk hK hKb e
  obtain ⟨h1, h2⟩ := sum_convex_pairing_le e hK.posSemidef (rateMax_convex hk) (rateMax_mono hk)
    (fun i => (htop i).2) hp hq
  refine ⟨h1, h2.trans ?_⟩
  have h3 : ∀ i, rate k (max (1 / (k : ℝ)) (e.top i)) = rate k (e.top i) := fun i => by
    rw [max_eq_right (htop i).1]
  simp only [h3]
  rw [le_div_iff₀ (by linarith), mul_comm, Finset.mul_sum]
  simp only [rate_eq_log hk (e.top_pos _) (htop _).2]
  have h4 : Real.log K.det = -((k * d : ℕ) * Real.log k) + Real.log S.det := by
    rw [hKdef, det_smul, Real.log_mul (by positivity) hS.det_pos.ne', Real.log_pow, one_div,
      Real.log_inv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have h5 := e.log_det
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at h4
  linarith

/-- The lower bound of Section 6 at finite dimension `d`, before the convexification: `d` rates
with a bounded mean whose average cost is at most the loss of the uniform average. A single cost can
exceed that loss. Convexity of the rate in the logarithm replaces the ordering of the partial
products. -/
theorem exists_rates_le_meanLoss {L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (S : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) (hS : ∀ j, (S j).PosDef)
    (hU : ∀ j, UnitBlocks (S j)) :
    ∃ r : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧
      (∑ i, r i) / d ≤ (∑ j, -Real.log (S j).det) / (2 * d * (k - 1) * L) ∧
      (∑ i, cost k L (r i)) / d ≤ meanLoss S fun _ => Real.sqrt (1 / k) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hinv := inv_models_pos hk
  set K : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ := fun j => (1 / (k : ℝ)) • S j
    with hKdef
  have hK : ∀ j, (K j).PosDef := fun j => (hS j).smul (by positivity)
  have hw : ∑ _i : Fin k, Real.sqrt (1 / k) ^ 2 = 1 := by
    rw [Real.sq_sqrt hinv.le]
    simp [hk0.ne']
  obtain ⟨p, q, t, hp, hq, hpos, ht, hloss⟩ :=
    exists_singular_bound hK (blockColumn_transpose_mul (d := d) hw)
  set ρ : Fin L → Fin d → ℝ := fun j i => ⟪q j i, Matrix.toEuclideanLin (K j) (p j i)⟫_ℝ with hρ
  have hlayer := fun j => layer_cost hk (hS j) (hU j) (hp j) (hq j)
  set u : Fin L → Fin d → ℝ := fun j i => max (1 / (k : ℝ)) (ρ j i) with hu
  have hu1 : ∀ j i, u j i < 1 := fun j i => max_lt (inv_models_lt_one hk) ((hlayer j).1 i)
  have hu0 : ∀ j i, 0 < u j i := fun j i => hinv.trans_le (le_max_left _ _)
  have hmem : ∀ j i, Real.log (u j i) ∈ Set.Ico (Real.log (1 / (k : ℝ))) 0 := fun j i =>
    ⟨Real.log_le_log hinv (le_max_left _ _), Real.log_neg (hu0 j i) (hu1 j i)⟩
  have hconv := rate_exp_convex hk
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin L)), 0 ≤ 1 / (L : ℝ) := fun _ _ => by positivity
  have hw1 : ∑ _j : Fin L, 1 / (L : ℝ) = 1 := by simp [hL0.ne']
  set a : Fin d → ℝ := fun i => ∑ j, (1 / (L : ℝ)) • Real.log (u j i) with ha
  have hamem : ∀ i, a i ∈ Set.Ico (Real.log (1 / (k : ℝ))) 0 := fun i =>
    hconv.1.sum_mem hw0 hw1 fun j _ => hmem j i
  have hexp : ∀ i, Real.exp (a i) ∈ Set.Ico (1 / (k : ℝ)) 1 := fun i =>
    ⟨(Real.log_le_iff_le_exp hinv).mp (hamem i).1, Real.exp_lt_one_iff.mpr (hamem i).2⟩
  have hpow : ∀ i, Real.exp (a i) ^ L = ∏ j, u j i := fun i => by
    rw [← Real.exp_nat_mul, ha]
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, mul_one_div_cancel hL0.ne', one_mul, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => Real.exp_log (hu0 j i)
  refine ⟨fun i => rate k (Real.exp (a i)), fun i => rate_nonneg hk (hexp i), ?_, ?_⟩
  · have h1 : ∀ i, rate k (Real.exp (a i)) ≤ ∑ j, 1 / (L : ℝ) * rate k (u j i) := fun i => by
      have h := hconv.map_sum_le hw0 hw1 fun j _ => hmem j i
      simp only [smul_eq_mul, Real.exp_log (hu0 _ i)] at h
      exact h
    have h2 : ∑ i, rate k (Real.exp (a i)) ≤
        ∑ j, 1 / (L : ℝ) * (-Real.log (S j).det / (2 * (k - 1))) := by
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hlayer j).2 (by positivity)
    rw [← Finset.mul_sum, ← Finset.sum_div] at h2
    have h3 : (∑ j, -Real.log (S j).det) / (2 * d * (k - 1) * L) =
        1 / (L : ℝ) * ((∑ j, -Real.log (S j).det) / (2 * (k - 1))) / d := by
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [h3]
    exact div_le_div_of_nonneg_right h2 hd0.le
  · have h1 : meanLoss S (fun _ => Real.sqrt (1 / k)) =
        frobSq (1 - (blockColumn (d := d) fun _ : Fin k => Real.sqrt (1 / k)).transpose *
          gramChain (blockColumn fun _ => Real.sqrt (1 / k)) L K) / d := by
      simp only [meanLoss, meanMap, scaleGram_uniform, hKdef]
    rw [h1]
    refine div_le_div_of_nonneg_right (le_trans (Finset.sum_le_sum fun i _ => ?_) hloss) hd0.le
    have h2 : t i ≤ ∏ j, u j i := (ht i).2.trans
      (Finset.prod_le_prod₀ (fun j _ => (hpos j i).le) fun j _ => le_max_right _ _)
    have h3 : ∏ j, u j i ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => (hu0 j i).le) fun j _ => (hu1 j i).le
    rw [cost, rateInv_rate hk (hexp i), hpow i]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- The lower bound of Section 6 in its final form, with the convex envelope of the cost. -/
theorem meanLoss_uniform_lower {L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (S : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) (hS : ∀ j, (S j).PosDef)
    (hU : ∀ j, UnitBlocks (S j)) :
    envelope k L ((∑ j, -Real.log (S j).det) / (2 * d * (k - 1) * L)) ≤
      meanLoss S fun _ => Real.sqrt (1 / k) := by
  obtain ⟨r, hr, hx, hloss⟩ := exists_rates_le_meanLoss hk hL hd S hS hU
  exact (envelope_le_mean hk hd r hr _ hx).trans hloss

end SharpLossBarrierAveragingAnyFixedNumberJointly
