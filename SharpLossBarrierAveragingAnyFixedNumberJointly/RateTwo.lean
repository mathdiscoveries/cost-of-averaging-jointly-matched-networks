/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The inverse rate for two models

The rate for two models is `J_2(u) = -log(4 u (1 - u)) / 2`, and its inverse on `[1/2, 1)` is
explicit.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

theorem rate_two {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    rate 2 u = -Real.log (4 * u * (1 - u)) / 2 := by
  have h2 : (0 : ℝ) < 1 - u := by linarith
  have h : 4 * u * (1 - u) = (2 * u) * (2 * (1 - u)) := by ring
  rw [h, Real.log_mul (by positivity) (by positivity), rate]
  norm_num

/-- The direct substitution at `k = 2` at the end of Section 7 of the written proof. -/
theorem rateInv_two {r : ℝ} (hr : 0 ≤ r) :
    rateInv 2 r = (1 + Real.sqrt (1 - Real.exp (-2 * r))) / 2 := by
  have he0 : 0 < Real.exp (-2 * r) := Real.exp_pos _
  have he1 : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  set q := Real.sqrt (1 - Real.exp (-2 * r)) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = 1 - Real.exp (-2 * r) := Real.sq_sqrt (by linarith)
  have hq1 : q < 1 := by nlinarith
  have hmem : (1 + q) / 2 ∈ Set.Ico (1 / ((2 : ℕ) : ℝ)) 1 := by
    constructor
    · push_cast; linarith
    · linarith
  have hval : rate 2 ((1 + q) / 2) = r := by
    rw [rate_two (by linarith) (by linarith)]
    have : 4 * ((1 + q) / 2) * (1 - (1 + q) / 2) = Real.exp (-2 * r) := by
      linear_combination -hq2
    rw [this, Real.log_exp]
    ring
  have hex : ∃ u ∈ Set.Ico (1 / ((2 : ℕ) : ℝ)) 1, rate 2 u = r := ⟨_, hmem, hval⟩
  have hm : rateInv 2 r ∈ Set.Ico (1 / ((2 : ℕ) : ℝ)) 1 := Function.invFunOn_mem hex
  have hv : rate 2 (rateInv 2 r) = r := Function.invFunOn_eq hex
  obtain ⟨hm1, hm2⟩ := hm
  push_cast at hm1
  set u := rateInv 2 r with hu
  have hu0 : 0 < u := by linarith
  rw [rate_two hu0 hm2] at hv
  have hpos : 0 < 4 * u * (1 - u) := by
    have : 0 < 1 - u := by linarith
    positivity
  have h3 : 4 * u * (1 - u) = Real.exp (-2 * r) := by
    rw [← Real.exp_log hpos]
    congr 1
    linarith
  have h4 : (2 * u - 1) ^ 2 = q ^ 2 := by rw [hq2, ← h3]; ring
  have h5 : 2 * u - 1 = q := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h | h
    · exact h
    · linarith
  linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
