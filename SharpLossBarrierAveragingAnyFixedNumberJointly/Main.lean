/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Attained
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Envelope
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Rate
public import SharpLossBarrierAveragingAnyFixedNumberJointly.RateTwo
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Vertex
import SharpLossBarrierAveragingAnyFixedNumberJointly.MainBounds
import SharpLossBarrierAveragingAnyFixedNumberJointly.PairGap
import SharpLossBarrierAveragingAnyFixedNumberJointly.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp loss barrier

The three theorems about random frames: `joint_matching_event` is the quantitative form on one
event, `simplex_matching_limit` is the limit in probability, which follows from it, and
`two_model_limit` is the case of two models.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Filter Topology

/-- **Quantitative form, all on one event.** Fix `k, L ≥ 2` and `a, ρ > 0`. There are `K`, `ε > 0`
and `d₀`, which depend only on these four numbers, such that for every `d ≥ d₀` one event `G` of
probability at least `1 - exp(-d³)` has the following properties for every choice of frames in `G`
and for both classes of labelings.

1. The barrier `Δ_(d,k)` over all probability vectors differs from `C_(k,L)(ρ)` by at most
   `K √(log d / d)`.
2. The same bound holds when only the uniform average `p = (1/k, …, 1/k)` is tested.
3. In every hidden layer, the Hausdorff distance in operator norm between the set `M_j` of
   matrices of labelings and the region `𝒮_(d,k)(ρ)` is at most `K √(log d / d)`.
4. If `k ≥ 3`, the barrier `Γ_(d,k)` over the probability vectors with at most two nonzero entries
   is at least `C_(2,L)(ρ) + ε`. The same lower bound holds when only the three midpoints of pairs
   among the first three models are tested. -/
theorem joint_matching_event (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (a ρ : ℝ) (ha : 0 < a)
    (hρ : 0 < ρ) :
    ∃ (K ε : ℝ) (d₀ : ℕ), 0 < ε ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ G : Set (Fin k × Fin L × Fin (blockCount ρ d) → Matrix.orthogonalGroup (Fin d) ℝ),
        MeasurableSet G ∧
        ENNReal.ofReal (1 - Real.exp (-(d : ℝ) ^ 3)) ≤ haarStackLaw k L (blockCount ρ d) d G ∧
        ∀ F ∈ G, ∀ cls : LabelClass,
          |minimaxExcess hL cls a F (probVectors k) - envelope k L ρ| ≤
            K * Real.sqrt (Real.log d / d) ∧
          |minimaxExcess hL cls a F {fun _ => 1 / (k : ℝ)} - envelope k L ρ| ≤
            K * Real.sqrt (Real.log d / d) ∧
          (∀ j : Fin L, gramDist (matchedGrams cls F j) (gramRegion k d ρ) ≤
            ENNReal.ofReal (K * Real.sqrt (Real.log d / d))) ∧
          (3 ≤ k →
            envelope 2 L ρ + ε ≤ minimaxExcess hL cls a F (pairPoints k) ∧
            envelope 2 L ρ + ε ≤ minimaxExcess hL cls a F (firstMidpoints k)) := by
  obtain ⟨K, hK, hgood⟩ := exists_good_event k L hk hρ
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL0 : (0 : ℝ) ≤ 6 * L * a := by positivity
  have hεex : ∃ ε > 0, 3 ≤ k → ∀ d : ℕ, 1 ≤ d →
      ∀ S : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ, (∀ j, S j ∈ gramRegion k d ρ) →
        ∃ p ∈ firstMidpoints k,
          envelope 2 L ρ + ε ≤ meanLoss S fun i => Real.sqrt (p i) := by
    by_cases h3 : 3 ≤ k
    · obtain ⟨ε, hε, h⟩ := pair_gap k L h3 hL hρ
      exact ⟨ε, hε, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h h3⟩
  obtain ⟨ε, hε, hgap⟩ := hεex
  set K' : ℝ := 6 * L * a + 4 * L * K + 1 + K with hK'
  have hK'0 : 0 < K' := by positivity
  have hev : ∀ᶠ d : ℕ in atTop,
      ∃ G : Set (Fin k × Fin L × Fin (blockCount ρ d) → Matrix.orthogonalGroup (Fin d) ℝ),
        MeasurableSet G ∧
        ENNReal.ofReal (1 - Real.exp (-(d : ℝ) ^ 3)) ≤ haarStackLaw k L (blockCount ρ d) d G ∧
        ∀ F ∈ G, ∀ cls : LabelClass,
          |minimaxExcess hL cls a F (probVectors k) - envelope k L ρ| ≤ K' * slack d ∧
          |minimaxExcess hL cls a F {fun _ => 1 / (k : ℝ)} - envelope k L ρ| ≤ K' * slack d ∧
          (∀ j : Fin L, gramDist (matchedGrams cls F j) (gramRegion k d ρ) ≤
            ENNReal.ofReal (K' * slack d)) ∧
          (3 ≤ k →
            envelope 2 L ρ + ε / 2 ≤ minimaxExcess hL cls a F (pairPoints k) ∧
            envelope 2 L ρ + ε / 2 ≤ minimaxExcess hL cls a F (firstMidpoints k)) := by
    filter_upwards [hgood, eventually_ge_atTop 1, eventually_log_ge 1,
      eventually_pow_le_blockCount 1 1 hρ,
      eventually_slack_le (show 0 < ε / 2 / K' by positivity)]
      with d ⟨G, hG, hGm, hGF⟩ hd hlog hcd hslack
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hs := slack_nonneg d
    have hsd := (one_div_le_slack hd hlog).2
    have hc : 1 ≤ blockCount ρ d := one_le_blockCount ρ d
    have hcs : 6 * L * a / (blockCount ρ d : ℝ) ≤ 6 * L * a * slack d := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ hsd) hL0
      exact one_div_le_one_div_of_le hd0 (by linarith)
    have hKs : 0 ≤ K * slack d := by positivity
    have herr : 6 * L * a / (blockCount ρ d : ℝ) + 4 * L * (K * slack d) + 1 / d ≤
        K' * slack d := by
      have : K' * slack d = 6 * L * a * slack d + 4 * L * (K * slack d) + slack d +
          K * slack d := by rw [hK']; ring
      linarith
    refine ⟨G, hG, hGm, fun F hF cls => ?_⟩
    have hgF := hGF F hF
    have hu := uniform_probVector_mem (k := k) (by omega)
    refine ⟨?_, ?_, fun j => ?_, fun h3 => ?_⟩
    · exact (abs_minimax_sub_envelope_le hk hL ha hρ hc hd hgF cls (isCompact_probVectors k)
        subset_rfl hu).trans herr
    · exact (abs_minimax_sub_envelope_le hk hL ha hρ hc hd hgF cls isCompact_singleton
        (Set.singleton_subset_iff.mpr hu) rfl).trans herr
    · refine (gramDist_le hgF cls j).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ (6 * L * a + 4 * L * K + 1) * slack d := by positivity
      rw [hK', add_mul]
      linarith
    · have hKε : K' * slack d ≤ ε / 2 := by
        rw [le_div_iff₀ hK'0] at hslack
        linarith
      have hd1 : 0 < 1 / (d : ℝ) := by positivity
      have key : ∀ P, IsLabeling cls P → ∃ p ∈ firstMidpoints k,
          envelope 2 L ρ + ε / 2 ≤ excess hL a F P p := by
        intro P hP
        choose Q hQ hPQ using hgF.outer cls P hP
        obtain ⟨p, hp, h1⟩ := hgap h3 d hd Q hQ
        refine ⟨p, hp, ?_⟩
        have h2 := (abs_le.mp (abs_excess_sub_le hL ha hc hd hP hQ hPQ
          (firstMidpoints_subset_pairPoints k hp).1)).1
        linarith
      exact ⟨le_minimaxExcess hL ha cls (isCompact_pairPoints k) fun P hP =>
        let ⟨p, hp, h⟩ := key P hP
        ⟨p, firstMidpoints_subset_pairPoints k hp, h⟩,
        le_minimaxExcess hL ha cls (firstMidpoints_finite k).isCompact key⟩
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp hev
  exact ⟨K', ε / 2, d₀, by positivity, hd₀⟩

/-- **Main theorem.** Fix the numbers `k ≥ 2` of models and `L ≥ 2` of hidden layers, and real
numbers `a, ρ > 0`. Let `c = ⌈exp(ρ d)⌉`, and let all blocks of the frames be independent and
Haar-uniform on `O(d)`.

1. For ordinary and for signed relabelings, the barrier `Δ_(d,k) = min_P max_p E(P, p)` over all
   probability vectors `p` tends to `C_(k,L)(ρ)` in probability as `d → ∞`: for every `ε > 0` the
   probability that they differ by more than `ε` tends to `0`. One labeling `P` is used for all
   `p`.
2. The limit is strictly increasing in the number of models: `C_(m,L)(ρ) < C_(m',L)(ρ)` for
   `2 ≤ m < m'`. -/
theorem simplex_matching_limit (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (a ρ : ℝ) (ha : 0 < a)
    (hρ : 0 < ρ) :
    (∀ (cls : LabelClass) (ε : ℝ), 0 < ε →
      Tendsto (fun d : ℕ => haarStackLaw k L (blockCount ρ d) d
        {F | ε < |minimaxExcess hL cls a F (probVectors k) - envelope k L ρ|}) atTop (𝓝 0)) ∧
    StrictMonoOn (fun m : ℕ => envelope m L ρ) (Set.Ici 2) := by
  refine ⟨fun cls ε hε => ?_, envelope_strictMonoOn_models hL hρ.le⟩
  obtain ⟨K, _, d₀, -, hev⟩ := joint_matching_event k L hk hL a ρ ha hρ
  have hsmall : ∀ᶠ d : ℕ in atTop, K * slack d ≤ ε := by
    have hK : 0 < |K| + 1 := by positivity
    filter_upwards [eventually_slack_le (show 0 < ε / (|K| + 1) by positivity)] with d hd
    rw [le_div_iff₀ hK] at hd
    have h1 : K * slack d ≤ |K| * slack d :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (slack_nonneg d)
    linarith [slack_nonneg d]
  have hexp : Tendsto (fun d : ℕ => ENNReal.ofReal (Real.exp (-(d : ℝ) ^ 3))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    exact (tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsmall, eventually_ge_atTop d₀] with d hd hdd
  obtain ⟨G, hG, hGm, hGF⟩ := hev d hdd
  have hsub : {F | ε < |minimaxExcess hL cls a F (probVectors k) - envelope k L ρ|} ⊆ Gᶜ := by
    intro F hF hFG
    rw [Set.mem_ofPred_eq] at hF
    exact absurd (((hGF F hFG cls).1).trans hd) (not_le.mpr hF)
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub hG, tsub_le_iff_right]
  calc (1 : ENNReal) = ENNReal.ofReal (Real.exp (-(d : ℝ) ^ 3) +
        (1 - Real.exp (-(d : ℝ) ^ 3))) := by simp
    _ ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) ^ 3)) +
        ENNReal.ofReal (1 - Real.exp (-(d : ℝ) ^ 3)) := ENNReal.ofReal_add_le
    _ ≤ _ := by gcongr

/-- **Two models.** For `L ≥ 2` and `a, ρ > 0` the barrier for two models tends to `C_(2,L)(ρ)` in
probability as `d → ∞`, for ordinary and for signed relabelings. The inverse rate in this limit is
`J_2⁻¹(r) = (1 + √(1 - e^(-2r))) / 2` for `r ≥ 0`. -/
theorem two_model_limit (L : ℕ) (hL : 2 ≤ L) (a ρ : ℝ) (ha : 0 < a) (hρ : 0 < ρ) :
    (∀ (cls : LabelClass) (ε : ℝ), 0 < ε →
      Tendsto (fun d : ℕ => haarStackLaw 2 L (blockCount ρ d) d
        {F | ε < |minimaxExcess hL cls a F (probVectors 2) - envelope 2 L ρ|}) atTop (𝓝 0)) ∧
    ∀ r : ℝ, 0 ≤ r → rateInv 2 r = (1 + Real.sqrt (1 - Real.exp (-2 * r))) / 2 := by
  exact ⟨(simplex_matching_limit 2 L le_rfl hL a ρ ha hρ).1, fun r hr => rateInv_two hr⟩

end SharpLossBarrierAveragingAnyFixedNumberJointly
