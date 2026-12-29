/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.BatchProb
public import SharpLossBarrierAveragingAnyFixedNumberJointly.InnerParams
import SharpLossBarrierAveragingAnyFixedNumberJointly.BatchRealize
import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussMoments
import SharpLossBarrierAveragingAnyFixedNumberJointly.Net
import SharpLossBarrierAveragingAnyFixedNumberJointly.OuterScore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preparations for realizing one matrix of the region

Section 3 of the written proof, for one hidden layer and one target matrix: the target is moved
slightly into the region, the tilted weight is written as a real function, and the parameters of the
trimming and of the matching are put together. The probability estimates are in `Inner`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

/-- The joint Gram matrix of the frames in layer `j` after the permutations `π` of the units. -/
def permGram {k L c d : ℕ} (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (π : Fin k → Equiv.Perm (Fin c × Fin d)) (j : Fin L) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ :=
  Matrix.of fun u v => (∑ x, frame F u.1 j (π u.1 x) u.2 * frame F v.1 j (π v.1 x) v.2) / c

/-- The weight of Section 3 for a matrix `T` that is slightly inside the region, as a real
function. -/
theorem exists_real_tilt (k : ℕ) : ∃ (D C : ℝ), 0 < D ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ ρ : ℝ,
    ∀ T : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ, T.PosDef → UnitBlocks T →
    (∀ A : Finset (Fin k), 2 ≤ A.card →
      -Real.log (subGram A T).det / (2 * d) ≤ (A.card - 1) * (ρ - D * slack d)) →
    ∃ w : (Fin k → Fin d → ℝ) → ℝ, Measurable w ∧ (∀ z, 0 ≤ w z) ∧
      ∫⁻ z, ENNReal.ofReal (w z) ∂tupleLaw k (sphereLaw d) ≤ 1 ∧
      1 - 1 / (d : ℝ) ^ 8 ≤ ∫ z, w z ∂tupleLaw k (sphereLaw d) ∧
      (∀ A : Finset (Fin k), A.Nonempty → ∀ φ : ({i // i ∈ A} → Fin d → ℝ) → ENNReal,
        Measurable φ → ∫⁻ z, φ (fun i => z i) * ENNReal.ofReal (w z) ∂tupleLaw k (sphereLaw d) ≤
          ENNReal.ofReal (sharedBound ρ d A.card) *
            ∫⁻ u, φ u ∂(Measure.pi fun _ : {i // i ∈ A} => sphereLaw d)) ∧
      ‖tiltedMoment w - T‖ ≤ k * (C / Real.sqrt d) := by
  obtain ⟨D, C, d₀, hD, hC, htilt⟩ := exists_tilt k 8
  refine ⟨D, C, hD, hC, ?_⟩
  filter_upwards [eventually_ge_atTop d₀, eventually_ge_atTop 1] with d hd₀ hd ρ T hT hU hdet
  obtain ⟨W, hWm, hW1, hW2, hW3, hW4⟩ := htilt d hd₀ ρ T hT hU hdet
  have hle : ∀ z, ENNReal.ofReal (W z).toReal ≤ W z := fun z => ENNReal.ofReal_toReal_le
  have hfin : ∀ᵐ z ∂tupleLaw k (sphereLaw d), W z < ⊤ :=
    ae_lt_top hWm (ne_top_of_le_ne_top ENNReal.one_ne_top hW2)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hwm : Measurable fun z => (W z).toReal := hWm.ennreal_toReal
  have hw1 : ∫⁻ z, ENNReal.ofReal (W z).toReal ∂tupleLaw k (sphereLaw d) ≤ 1 :=
    (lintegral_mono hle).trans hW2
  refine ⟨fun z => (W z).toReal, hwm, fun z => ENNReal.toReal_nonneg, hw1, ?_, ?_, ?_⟩
  · rw [integral_toReal hWm.aemeasurable hfin, one_div]
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hW2)).mp hW1
  · intro A hA φ hφ
    refine (lintegral_mono fun z => mul_le_mul_right (hle z) _).trans ?_
    refine (hW3 A hA φ hφ).trans (le_of_eq ?_)
    congr 1
    have hA1 : 1 ≤ A.card := Finset.card_pos.mpr hA
    rw [sharedBound]
    by_cases h1 : A.card = 1
    · simp [h1]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
      rfl
  · refine opNorm_le_of_block_forms _ (by positivity) fun i l x y => ?_
    have h := hW4 i l x y
    refine le_trans (le_of_eq ?_) h
    congr 1
    have hint := fun s t => integrable_weight_mul hwm (fun z => ENNReal.toReal_nonneg) hw1 hd
      (i, s) (l, t)
    have h2 : ∫ z, (∑ s, x s * z i s) * (∑ t, y t * z l t) * (W z).toReal
        ∂(Measure.pi fun _ : Fin k => sphereLaw d) =
        ∑ s, ∑ t, x s * tiltedMoment (fun z => (W z).toReal) (i, s) (l, t) * y t := by
      have h3 : ∀ z : Fin k → Fin d → ℝ, (∑ s, x s * z i s) * (∑ t, y t * z l t) * (W z).toReal =
          ∑ s, ∑ t, (x s * y t) * ((W z).toReal * (z i s * z l t)) := by
        intro z
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
      simp only [h3]
      rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (hint s t).const_mul _]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum _ fun t _ => (hint s t).const_mul _]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul, tiltedMoment, Matrix.of_apply]
      ring
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.sub_apply]; ring

/-- The shrinkage of the target that starts Section 3. -/
theorem shrink_target {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) {ρ D b : ℝ} (hρ : 0 < ρ) (hD : 0 < D)
    (hb : 0 ≤ b) (hDb : D * b ≤ ρ) {Q : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ}
    (hQ : Q ∈ gramRegion k d ρ) :
    ∃ T : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ, T.PosDef ∧ UnitBlocks T ∧
      (∀ A : Finset (Fin k), 2 ≤ A.card →
        -Real.log (subGram A T).det / (2 * d) ≤ (A.card - 1) * (ρ - D * b)) ∧
      ‖T - Q‖ ≤ D / ρ * (k + 1) * b := by
  obtain ⟨hQpd, hQu, hQd⟩ := hQ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨t, ht⟩ : ∃ t, t = 1 - D * b / ρ := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by
    have := (div_le_one hρ).mpr hDb
    linarith
  have ht1 : t ≤ 1 := by
    have : 0 ≤ D * b / ρ := by positivity
    linarith
  refine ⟨1 + t • (Q - 1), posDef_shrink hQpd ht0 ht1, fun i s s' => ?_, fun A hA => ?_, ?_⟩
  · have h1 := hQu i s s'
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, h1, Matrix.one_apply,
      Prod.mk.injEq, true_and, smul_eq_mul]
    ring
  · have h1 : subGram A (1 + t • (Q - 1)) = 1 + t • (subGram A Q - 1) := by
      have h2 : (1 : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) + t • (Q - 1) =
          t • Q + (1 - t) • 1 := by
        module
      rw [h2, subGram_add_one]; module
    have hApd : (subGram A Q).PosDef := by
      refine hQpd.submatrix ?_
      rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨a', ha'⟩, s'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have h3 := log_det_shrink hApd ht0 ht1
    have h4 := hQd A hA
    change -Real.log (subGram A Q).det / (2 * d) ≤ _ at h4
    rw [h1]
    calc -Real.log (1 + t • (subGram A Q - 1)).det / (2 * d) ≤
        t * (-Real.log (subGram A Q).det / (2 * d)) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ t * ((A.card - 1) * ρ) := by gcongr
      _ = (A.card - 1) * (ρ - D * b) := by rw [ht]; field_simp
  · have h1 : 1 + t • (Q - 1) - Q = (t - 1) • (Q - 1) := by
      module
    have h2 : ‖t - 1‖ = D * b / ρ := by
      have : t - 1 = -(D * b / ρ) := by rw [ht]; ring
      rw [this, norm_neg, Real.norm_of_nonneg (by positivity)]
    rw [h1, norm_smul, h2]
    calc D * b / ρ * ‖Q - 1‖ ≤ D * b / ρ * (k + 1) := by
          gcongr
          exact opNorm_sub_one_le hk hQpd.posSemidef hQu
      _ = _ := by ring

theorem one_div_le_slack {d : ℕ} (hd : 1 ≤ d) (hlog : 1 ≤ Real.log d) :
    1 / Real.sqrt d ≤ slack d ∧ 1 / (d : ℝ) ≤ slack d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : 1 / Real.sqrt d ≤ slack d := by
    rw [slack, one_div, ← Real.sqrt_inv, ← one_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog hd0.le)
  refine ⟨h1, le_trans ?_ h1⟩
  refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr hd0) ?_
  rw [Real.sqrt_le_left hd0.le]
  nlinarith

/-- The size of the shared-unit bound, in the two forms that the trimming needs. -/
theorem overlap_bounds {k d : ℕ} {ξ : ℝ} (hd2 : 2 ≤ d) (hξ0 : 0 ≤ ξ)
    (hoverlap : (2 * (k : ℝ) ^ 2 + 2) * (d : ℝ) ^ 6 * ξ ≤ codBound d) (hδ1 : codBound d ≤ 1) :
    (k : ℝ) ^ 2 * ξ / codBound d ≤ 1 / (d : ℝ) ^ 3 ∧
      ξ + 2 * (1 / (d : ℝ) ^ 8) ≤ (1 / (d : ℝ) ^ 3) ^ 2 := by
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hδ : 0 < codBound d := Real.exp_pos _
  have hd6 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  have hξ1 : (k : ℝ) ^ 2 * ξ / codBound d ≤ 1 / (d : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ hδ hd3, one_mul]
    refine le_trans ?_ hoverlap
    have h1 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 6 := pow_le_pow_right₀ hd1 (by norm_num)
    calc (k : ℝ) ^ 2 * ξ * (d : ℝ) ^ 3 ≤ (2 * (k : ℝ) ^ 2 + 2) * ξ * (d : ℝ) ^ 6 := by
          gcongr
          nlinarith [sq_nonneg (k : ℝ)]
      _ = _ := by ring
  have hξ2 : ξ + 2 * (1 / (d : ℝ) ^ 8) ≤ (1 / (d : ℝ) ^ 3) ^ 2 := by
    have h1 : ξ ≤ 1 / 2 * (1 / (d : ℝ) ^ 6) := by
      rw [mul_one_div, le_div_iff₀ hd6]
      have h2 : 2 * (d : ℝ) ^ 6 * ξ ≤ (2 * (k : ℝ) ^ 2 + 2) * (d : ℝ) ^ 6 * ξ := by
        gcongr
        nlinarith [sq_nonneg (k : ℝ)]
      have := (h2.trans hoverlap).trans hδ1
      linarith
    have h3 : 2 * (1 / (d : ℝ) ^ 8) ≤ 1 / 2 * (1 / (d : ℝ) ^ 6) := by
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hd6]
      have h4 : (d : ℝ) ^ 8 = (d : ℝ) ^ 6 * (d : ℝ) ^ 2 := by ring
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith) hd6.le]
    have h5 : (1 / (d : ℝ) ^ 3) ^ 2 = 1 / (d : ℝ) ^ 6 := by
      rw [div_pow, one_pow, ← pow_mul]
    rw [h5]
    linarith
  exact ⟨hξ1, hξ2⟩

/-- The deterministic half of Section 3: when the averages of the trimmed weights over the batches
are close to `M`, the permutations of `BatchRealize` give a joint Gram matrix close to `M`. -/
theorem realize_of_averages (k : ℕ) (hk : 2 ≤ k) : ∃ K₁ : ℝ, 0 < K₁ ∧
    ∀ {L m c d : ℕ} (h : d ^ 12 * m ≤ c), 1 ≤ m → 2 ≤ d → c ≤ d ^ 12 * m + d ^ 12 →
    2 * (d : ℝ) ^ 15 ≤ c →
    codBound d * ((1 - 1 / (d : ℝ) ^ 3)⁻¹) ^ (k * roundCount d) ≤ 1 →
    1 / (d : ℝ) ^ 3 + (1 - 1 / (d : ℝ) ^ 3) ^ roundCount d + Real.sqrt (codBound d *
      ((1 - 1 / (d : ℝ) ^ 3)⁻¹) ^ (k * roundCount d)) / (1 / (d : ℝ) ^ 3) ≤ 3 / (d : ℝ) ^ 3 →
    ∀ U : (Fin k → Fin m → Fin d → ℝ) → (Fin k → Fin m) → ℝ,
    (∀ y e, 0 ≤ U y e) → (∀ y i x, ∑ e with e i = x, U y e ≤ 1) →
    (∀ y i l x x', i ≠ l → ∑ e with e i = x ∧ e l = x', U y e ≤ codBound d) →
    ∀ (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin L)
      (M : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ),
    (∀ r u v, |(∑ β : Fin (d ^ 12), weightMat (U (batchLists h F j (β, r)))
      (batchLists h F j (β, r)) u v) / ((d ^ 12 : ℕ) : ℝ) - M u v| ≤
        (1 + (k + 1)) / (d : ℝ) ^ 2) →
    (∀ r : Fin d, (∑ β : Fin (d ^ 12), (m - ∑ e, U (batchLists h F j (β, r)) e) / m) /
      ((d ^ 12 : ℕ) : ℝ) ≤ (k + 3) / (d : ℝ) ^ 3) →
    ∃ π : Fin k → Equiv.Perm (Fin c × Fin d), ‖permGram F π j - M‖ ≤ K₁ / d := by
  obtain ⟨Cr, hCr, hreal⟩ := exists_batch_matchings k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set K₁ : ℝ := 1 + (1 + (k + 1) + (k + 3 + 3 * Cr) + 2 * k) with hK₁
  refine ⟨k * K₁, by positivity, ?_⟩
  intro L m c d hNm hm1 hd2 hcN hcbig hround1 hround2 U hU0 hUdeg hUcod F j M hF1 hF2
  have hd : 1 ≤ d := by omega
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hN : 1 ≤ d ^ 12 := Nat.one_le_pow _ _ hd
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) hcbig
  have hη2 : 1 / (d : ℝ) ^ 3 ≤ 1 / 2 := by
    refine one_div_le_one_div_of_le two_pos (hd2'.trans (le_self_pow₀ hd1 (by norm_num)))
  have hcount : (((d ^ 12 : ℕ) : ℝ) * d) * ((k * d) ^ 2 * (2 * d) ^ 2) ≤
      (((d ^ 12 : ℕ) : ℝ) * d * (2 * k / (d : ℝ) ^ 2)) ^ 2 := by
    push_cast
    have h1 : ((d : ℝ) ^ 12 * d) * ((k * d) ^ 2 * (2 * d) ^ 2) =
        4 * (k : ℝ) ^ 2 * (d : ℝ) ^ 17 := by ring
    have h2 : ((d : ℝ) ^ 12 * d * (2 * k / (d : ℝ) ^ 2)) ^ 2 =
        4 * (k : ℝ) ^ 2 * (d : ℝ) ^ 22 := by field_simp; ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 (by norm_num)) (by positivity)
  obtain ⟨σ, hσ⟩ := hreal hNm hN hm1 hd U (codBound d) (1 / (d : ℝ) ^ 3) (roundCount d) hU0 hUdeg
    hUcod (Real.exp_pos _).le (by positivity) hη2 hround1 F j M ((1 + (k + 1)) / (d : ℝ) ^ 2)
    ((k + 3) / (d : ℝ) ^ 3) (2 * k / (d : ℝ) ^ 2) (by positivity) hF1 hF2 hcount
  refine ⟨batchPerm hNm σ, ?_⟩
  have hentry : ∀ u v, |(permGram F (batchPerm hNm σ) j - M) u v| ≤
      K₁ / (d : ℝ) ^ 2 := by
    intro u v
    have h1 := abs_batchGram_sub_le hNm hN hm1 hd hcN F j σ u v
    have h2 := hσ u v
    have h3 := abs_sub_le (permGram F (batchPerm hNm σ) j u v)
      ((∑ p, matchMat (σ p) (batchLists hNm F j p) u v) / (((d ^ 12 : ℕ) : ℝ) * d))
      (M u v)
    have h4 : 2 * ((d ^ 12 : ℕ) : ℝ) * d / c ≤ 1 / (d : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hc0 (by positivity)]
      push_cast
      calc 2 * (d : ℝ) ^ 12 * (d : ℝ) * (d : ℝ) ^ 2 = 2 * (d : ℝ) ^ 15 := by ring
        _ ≤ 1 * (c : ℝ) := by rw [one_mul]; exact hcbig
    have h5 : d * ((k + 3) / (d : ℝ) ^ 3 + Cr * (3 / (d : ℝ) ^ 3)) =
        (k + 3 + 3 * Cr) / (d : ℝ) ^ 2 := by field_simp
    have h6 : d * ((k + 3) / (d : ℝ) ^ 3 + Cr * (1 / (d : ℝ) ^ 3 +
        (1 - 1 / (d : ℝ) ^ 3) ^ roundCount d + Real.sqrt (codBound d *
          ((1 - 1 / (d : ℝ) ^ 3)⁻¹) ^ (k * roundCount d)) / (1 / (d : ℝ) ^ 3))) ≤
        (k + 3 + 3 * Cr) / (d : ℝ) ^ 2 := by
      rw [← h5]; gcongr
    have h7 : K₁ / (d : ℝ) ^ 2 = 1 / (d : ℝ) ^ 2 + ((1 + (k + 1)) / (d : ℝ) ^ 2 +
        (k + 3 + 3 * Cr) / (d : ℝ) ^ 2 + 2 * k / (d : ℝ) ^ 2) := by rw [hK₁]; ring
    rw [Matrix.sub_apply, h7]
    refine h3.trans (add_le_add (h1.trans h4) (h2.trans ?_))
    linarith
  have hop := opNorm_le_of_entries (permGram F (batchPerm hNm σ) j - M)
    (by positivity) hentry
  have hcard : Real.sqrt ((Fintype.card (Fin k × Fin d) : ℝ) * Fintype.card (Fin k × Fin d)) =
      k * d := by
    rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    push_cast; rfl
  rw [hcard] at hop
  refine hop.trans (le_of_eq ?_)
  field_simp

end SharpLossBarrierAveragingAnyFixedNumberJointly
