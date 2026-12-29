/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.InnerTarget
import SharpLossBarrierAveragingAnyFixedNumberJointly.Net
import SharpLossBarrierAveragingAnyFixedNumberJointly.Outer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realizing the matrices of the region

The conclusion of Section 3 of the written proof for one hidden layer: outside a
small event, every matrix `Q` of the region has permutations of the units whose joint Gram matrix is
within `O(√(log d / d))` of `Q`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

/-- **Section 3 for one target matrix.** -/
theorem inner_one (k L : ℕ) (hk : 2 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ d : ℕ in atTop, ∀ j : Fin L, ∀ Q ∈ gramRegion k d ρ,
      ∃ Bad : Set (Fin k × Fin L × Fin (blockCount ρ d) → Matrix.orthogonalGroup (Fin d) ℝ),
        (haarStackLaw k L (blockCount ρ d) d).real Bad ≤
          4 * (k * d : ℝ) ^ 2 * d * Real.exp (-((d : ℝ) ^ 6 / 2)) ∧
        ∀ F ∉ Bad, ∃ π : Fin k → Equiv.Perm (Fin (blockCount ρ d) × Fin d),
          ‖permGram F π j - Q‖ ≤ K * slack d := by
  obtain ⟨D, Ct, hD, hCt, htilt⟩ := exists_real_tilt k
  obtain ⟨K₁, hK₁, hreal⟩ := realize_of_averages k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨K₁ + k * Ct + D / ρ * (k + 1), by positivity, ?_⟩
  filter_upwards [htilt, eventually_batchSize hρ, eventually_overlap_le k hρ,
    eventually_rounding_error k, eventually_ge_atTop 2, eventually_log_ge 1,
    eventually_slack_le (show 0 < ρ / D by positivity), eventually_pow_le_blockCount 2 15 hρ]
    with d htiltd hm hoverlap hround hd2 hlog hslack hcbig j Q hQ
  have hd : 1 ≤ d := by omega
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨hm1, -⟩ := hm
  obtain ⟨hround1, hround2⟩ := hround
  set c := blockCount ρ d with hc
  set m := batchSize ρ d with hmdef
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hN : 1 ≤ d ^ 12 := Nat.one_le_pow _ _ hd
  have hNm : d ^ 12 * m ≤ c := Nat.mul_div_le _ _
  have hcN : c ≤ d ^ 12 * m + d ^ 12 := by
    have := Nat.lt_div_mul_add (a := c) (show 0 < d ^ 12 by positivity)
    rw [hmdef, batchSize, mul_comm (d ^ 12)]
    exact this.le
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) hcbig
  have hδ : 0 < codBound d := Real.exp_pos _
  have hδ1 : codBound d ≤ 1 := by
    rw [codBound, Real.exp_le_one_iff]
    have := slack_nonneg d
    have : 0 ≤ 1 / 4 * (d * slack d) := by positivity
    linarith
  -- the target, moved slightly into the region, and its weight
  obtain ⟨T, hTpd, hTu, hTd, hTQ⟩ := shrink_target (by omega) hd hρ hD (slack_nonneg d)
    (by rw [le_div_iff₀ hD] at hslack; linarith) hQ
  obtain ⟨w, hw, hw0, hw1, hwτ, hcond, hwT⟩ := htiltd ρ T hTpd hTu hTd
  set ξ := overlap k m (sharedBound ρ d) with hξ
  have hξ0 : 0 ≤ ξ := overlap_nonneg (sharedBound_nonneg ρ d)
  have hd6 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
  have hd3 : (0 : ℝ) < (d : ℝ) ^ 3 := by positivity
  obtain ⟨hξ1, hξ2⟩ := overlap_bounds hd2 hξ0 hoverlap hδ1
  set B : ℝ := (k + 1) / (d : ℝ) ^ 3 with hB
  have hloss : ∫ y, ∑ e, (edgeWeight w y e - listTrim (codBound d) (edgeWeight w y) e)
      ∂sphereLists k m d ≤ m * B := by
    refine (integral_trim_loss_le (sphereLaw d) hw hw0 hw1 (sharedBound_nonneg ρ d)
      (by simp [sharedBound]) (by simp [sharedBound]) hcond (by omega) hm1 hwτ hδ
      (show (0 : ℝ) < 1 / (d : ℝ) ^ 3 by positivity) hξ2).trans ?_
    have h1 : (k : ℝ) ^ 2 * m * ξ / codBound d = m * ((k : ℝ) ^ 2 * ξ / codBound d) := by ring
    rw [← hξ, h1]
    have h2 : (m : ℝ) * B = k * m * (1 / (d : ℝ) ^ 3) + m * (1 / (d : ℝ) ^ 3) := by
      rw [hB]; field_simp
    rw [h2]
    gcongr
  -- the trimmed weights as a function of the lists
  let U : (Fin k → Fin m → Fin d → ℝ) → (Fin k → Fin m) → ℝ := fun y =>
    listTrim (codBound d) (edgeWeight w y)
  have hu := fun y => edgeWeight_nonneg (m := m) hw0 y
  have hU0 : ∀ y e, 0 ≤ U y e := fun y e => listTrim_nonneg (hu y) e
  have hUdeg : ∀ y i x, ∑ e with e i = x, U y e ≤ 1 := fun y i x => degree_trimmed_le (hu y) i x
  have hUcod : ∀ y i l x x', i ≠ l → ∑ e with e i = x ∧ e l = x', U y e ≤ codBound d :=
    fun y i l x x' hil => codegree_trimmed_le (hu y) hδ.le i l x x' hil
  have hUm : ∀ e, Measurable fun y => U y e := measurable_trimmed_edgeWeight hw _
  have hUsum : ∀ y, ∑ e, U y e ≤ m := fun y => sum_le_card (by omega) (hUdeg y)
  let Φ : (Fin k × Fin d) × (Fin k × Fin d) → (Fin k → Fin m → Fin d → ℝ) → ℝ := fun q y =>
    weightMat (U y) y q.1 q.2
  let Ψ : (Fin k → Fin m → Fin d → ℝ) → ℝ := fun y => (m - ∑ e, U y e) / m
  have hΦm : ∀ q, Measurable (Φ q) := fun q => measurable_weightMat hUm q.1 q.2
  have hΨm : Measurable Ψ :=
    (measurable_const.sub (Finset.measurable_sum _ fun e _ => hUm e)).div_const _
  let bad₁ : Fin d × ((Fin k × Fin d) × (Fin k × Fin d)) →
      Set (Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) := fun p =>
    {F | 1 / (d : ℝ) ^ 2 < |(∑ β : Fin (d ^ 12), Φ p.2 (batchLists hNm F j (β, p.1))) /
      ((d ^ 12 : ℕ) : ℝ) - ∫ y, Φ p.2 y ∂sphereLists k m d|}
  let bad₂ : Fin d → Set (Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) := fun r =>
    {F | 1 / (d : ℝ) ^ 3 < |(∑ β : Fin (d ^ 12), Ψ (batchLists hNm F j (β, r))) /
      ((d ^ 12 : ℕ) : ℝ) - ∫ y, Ψ y ∂sphereLists k m d|}
  have hbad₁ : ∀ p, (haarStackLaw k L c d).real (bad₁ p) ≤
      2 * Real.exp (-((d : ℝ) ^ 6 / 2)) := by
    intro p
    refine (measure_batch_deviation_le hNm hN hd j p.1 (Φ p.2) (hΦm p.2) (a := -d) (b := d)
      (by linarith) (fun y hy => abs_le.mp (abs_weightMat_le hm1 (hU0 y) (hUsum y) hy _ _))
      (by positivity)).trans (le_of_eq ?_)
    congr 3
    push_cast
    field_simp
    ring
  have hbad₂ : ∀ r, (haarStackLaw k L c d).real (bad₂ r) ≤
      2 * Real.exp (-((d : ℝ) ^ 6 / 2)) := by
    intro r
    refine (measure_batch_deviation_le hNm hN hd j r Ψ hΨm (a := 0) (b := 1)
      zero_lt_one (fun y _ => ⟨?_, ?_⟩) (by positivity)).trans ?_
    · exact div_nonneg (sub_nonneg.mpr (hUsum y)) hm0.le
    · rw [div_le_one hm0]
      linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => hU0 y e]
    · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) two_pos.le
      have h1 : 2 * ((d ^ 12 : ℕ) : ℝ) * (1 / (d : ℝ) ^ 3) ^ 2 / (1 - 0) ^ 2 =
          2 * (d : ℝ) ^ 6 := by
        push_cast
        field_simp
        ring
      rw [h1]
      linarith
  refine ⟨(⋃ p, bad₁ p) ∪ ⋃ r, bad₂ r, ?_, fun F hF => ?_⟩
  · refine (measureReal_union_le _ _).trans ?_
    have h1 : (haarStackLaw k L c d).real (⋃ p, bad₁ p) ≤
        d * (k * d : ℝ) ^ 2 * (2 * Real.exp (-((d : ℝ) ^ 6 / 2))) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      refine (Finset.sum_le_sum fun p _ => hbad₁ p).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      simp only [Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have h2 : (haarStackLaw k L c d).real (⋃ r, bad₂ r) ≤
        d * (2 * Real.exp (-((d : ℝ) ^ 6 / 2))) := by
      refine (measureReal_iUnion_fintype_le _).trans ?_
      refine (Finset.sum_le_sum fun r _ => hbad₂ r).trans (le_of_eq ?_)
      simp
    have h3 : (1 : ℝ) ≤ (k * d : ℝ) ^ 2 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hk1 hd1)
    have h4 : d * (2 * Real.exp (-((d : ℝ) ^ 6 / 2))) ≤
        d * (k * d : ℝ) ^ 2 * (2 * Real.exp (-((d : ℝ) ^ 6 / 2))) := by
      have : (d : ℝ) ≤ d * (k * d : ℝ) ^ 2 := le_mul_of_one_le_right hd0.le h3
      gcongr
    linarith
  · simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, bad₁, bad₂, Set.mem_ofPred_eq,
      not_lt] at hF
    obtain ⟨hF1, hF2⟩ := hF
    have hmean1 : ∀ q : (Fin k × Fin d) × (Fin k × Fin d),
        |∫ y, Φ q y ∂sphereLists k m d - tiltedMoment w q.1 q.2| ≤ d * B := fun q =>
      abs_integral_trimmed_sub_le hw hw0 hw1 (by omega) hm1 hd _ hloss q.1 q.2
    have hmean2 : ∫ y, Ψ y ∂sphereLists k m d ≤ 1 / (d : ℝ) ^ 8 + B :=
      integral_deficit_le hw hw0 hw1 (by omega) hm1 _ hwτ hloss
    have hdB : d * B = (k + 1) / (d : ℝ) ^ 2 := by rw [hB]; field_simp
    obtain ⟨π, hπ⟩ := hreal hNm hm1 hd2 hcN hcbig hround1 hround2 U hU0 hUdeg hUcod F j
      (tiltedMoment w) (fun r u v => by
        have h1 := hF1 (r, (u, v))
        have h2 := hmean1 (u, v)
        have h3 := abs_sub_le ((∑ β : Fin (d ^ 12), Φ (u, v) (batchLists hNm F j (β, r))) /
          ((d ^ 12 : ℕ) : ℝ)) (∫ y, Φ (u, v) y ∂sphereLists k m d) (tiltedMoment w u v)
        rw [hdB] at h2
        have h4 : (1 + (k + 1)) / (d : ℝ) ^ 2 = 1 / (d : ℝ) ^ 2 + (k + 1) / (d : ℝ) ^ 2 := by ring
        rw [h4]
        exact h3.trans (add_le_add h1 h2)) (fun r => by
        have h1 := (abs_le.mp (hF2 r)).2
        have h2 : 1 / (d : ℝ) ^ 8 ≤ 1 / (d : ℝ) ^ 3 :=
          one_div_le_one_div_of_le hd3 (pow_le_pow_right₀ hd1 (by norm_num))
        have h3 : (k + 3) / (d : ℝ) ^ 3 = 1 / (d : ℝ) ^ 3 + 1 / (d : ℝ) ^ 3 + B := by
          rw [hB]; ring
        rw [h3]
        change (∑ β : Fin (d ^ 12), Ψ (batchLists hNm F j (β, r))) / ((d ^ 12 : ℕ) : ℝ) ≤ _
        linarith)
    refine ⟨π, ?_⟩
    obtain ⟨hs1, hs2⟩ := one_div_le_slack hd hlog
    have e1 : K₁ / d ≤ K₁ * slack d := by
      rw [div_eq_mul_one_div]
      gcongr
    have e2 : k * (Ct / Real.sqrt d) ≤ k * Ct * slack d := by
      have : k * (Ct / Real.sqrt d) = k * Ct * (1 / Real.sqrt d) := by ring
      rw [this]
      gcongr
    have e3 : permGram F π j - Q = (permGram F π j - tiltedMoment w) + (tiltedMoment w - T) +
        (T - Q) := by abel
    rw [e3]
    refine (norm_add₃_le).trans ?_
    linarith

/-- A common permutation of the units of all models does not change the joint Gram matrix, so model
`0` can keep its labels. -/
theorem permGram_mul {k L c d : ℕ} (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (π : Fin k → Equiv.Perm (Fin c × Fin d)) (τ : Equiv.Perm (Fin c × Fin d)) (j : Fin L) :
    permGram F (fun i => π i * τ) j = permGram F π j := by
  ext u v
  simp only [permGram, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Equiv.sum_comp τ fun x => frame F u.1 j (π u.1 x) u.2 * frame F v.1 j (π v.1 x) v.2]

/-- **Section 3, all targets at once.** The union bound over a net of the region. -/
theorem inner_bound (k L : ℕ) (hk : 2 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K : ℝ, 0 < K ∧
    ∀ᶠ d : ℕ in atTop, ∀ j : Fin L,
      ∃ Bad : Set (Fin k × Fin L × Fin (blockCount ρ d) → Matrix.orthogonalGroup (Fin d) ℝ),
        (haarStackLaw k L (blockCount ρ d) d).real Bad ≤ Real.exp (-(3 * (d : ℝ) ^ 3)) ∧
        ∀ F ∉ Bad, ∀ Q ∈ gramRegion k d ρ,
          ∃ π : Fin k → Equiv.Perm (Fin (blockCount ρ d) × Fin d),
            (∀ i : Fin k, i.val = 0 → π i = 1) ∧ ‖permGram F π j - Q‖ ≤ K * slack d := by
  obtain ⟨K, hK, hone⟩ := inner_one k L hk hρ
  refine ⟨K + k, by positivity, ?_⟩
  filter_upwards [hone, eventually_entry_union_le k, eventually_ge_atTop 1, eventually_log_ge 1]
    with d hone hunion hd hlog j
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  let U : Set ((Fin k × Fin d) × (Fin k × Fin d) → ℝ) :=
    {t | Matrix.of (fun u v => t (u, v)) ∈ gramRegion k d ρ}
  have hU : ∀ t ∈ U, ∀ q, |t q| ≤ 1 := by
    intro t ht q
    rw [Set.mem_ofPred_eq] at ht
    have h1 := abs_apply_le_one ht.1.posSemidef (fun u => by
      have := ht.2.1 u.1 u.2 u.2
      rw [Matrix.one_apply_eq] at this
      exact this) q.1 q.2
    simpa using h1
  obtain ⟨V, hVU, hVcard, hV⟩ := exists_net U hU (d ^ 3) (Nat.one_le_pow _ _ hd)
  choose bad hbad hgood using fun (v : {v // v ∈ V}) =>
    hone j (Matrix.of fun u v' => v.1 (u, v')) (hVU v.1 v.2)
  refine ⟨⋃ v, bad v, ?_, fun F hF Q hQ => ?_⟩
  · refine (measureReal_iUnion_fintype_le _).trans ?_
    refine (Finset.sum_le_sum fun v _ => hbad v).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
    refine le_trans ?_ hunion
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : (V.card : ℝ) ≤ ((3 * d ^ 3) ^ Fintype.card ((Fin k × Fin d) × (Fin k × Fin d)) : ℕ) :=
      by exact_mod_cast hVcard
    refine h1.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rw [pow_two (k * d)]
  · obtain ⟨v, hvV, hv⟩ := hV (fun q => Q q.1 q.2) hQ
    simp only [Set.mem_iUnion, not_exists] at hF
    obtain ⟨π, hπ⟩ := hgood ⟨v, hvV⟩ F (hF _)
    let i₀ : Fin k := ⟨0, by omega⟩
    refine ⟨fun i => π i * (π i₀)⁻¹, fun i hi => ?_, ?_⟩
    · obtain rfl : i = i₀ := Fin.ext hi
      exact mul_inv_cancel _
    · rw [permGram_mul]
      have h1 : ‖(Matrix.of fun u v' => v (u, v')) - Q‖ ≤ k * slack d := by
        have h2 := opNorm_le_of_entries ((Matrix.of fun u v' => v (u, v')) - Q)
          (δ := 1 / (d : ℝ) ^ 3) (by positivity) fun u w => by
            rw [Matrix.sub_apply, Matrix.of_apply, abs_sub_comm]
            exact_mod_cast hv (u, w)
        have hcard : Real.sqrt ((Fintype.card (Fin k × Fin d) : ℝ) *
            Fintype.card (Fin k × Fin d)) = k * d := by
          rw [Real.sqrt_mul_self (Nat.cast_nonneg _), Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin]
          push_cast; rfl
        rw [hcard] at h2
        refine h2.trans ?_
        have h3 : k * d * (1 / (d : ℝ) ^ 3) = k * (1 / (d : ℝ) ^ 2) := by field_simp
        rw [h3]
        have h4 : 1 / (d : ℝ) ^ 2 ≤ 1 / d :=
          one_div_le_one_div_of_le hd0 (le_self_pow₀ hd1 (by norm_num))
        exact mul_le_mul_of_nonneg_left (h4.trans (one_div_le_slack hd hlog).2) (Nat.cast_nonneg _)
      calc ‖permGram F π j - Q‖ ≤ ‖permGram F π j - Matrix.of fun u v' => v (u, v')‖ +
            ‖(Matrix.of fun u v' => v (u, v')) - Q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (K + k) * slack d := by linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
