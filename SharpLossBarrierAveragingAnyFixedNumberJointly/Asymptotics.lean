/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for large dimension

The statements "for large `d`" in Sections 1 and 3 of the written proof, for `b = √(log d / d)` and
`c = ⌈exp(ρ d)⌉`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Filter Topology

/-- The number `b = √(log d / d)` of the written proof. -/
def slack (d : ℕ) : ℝ := Real.sqrt (Real.log d / d)

theorem slack_nonneg (d : ℕ) : 0 ≤ slack d := Real.sqrt_nonneg _

theorem mul_slack_sq {d : ℕ} (hd : 1 ≤ d) : (d : ℝ) * slack d ^ 2 = Real.log d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h : 0 ≤ Real.log d / d := div_nonneg (Real.log_natCast_nonneg d) hd0.le
  rw [slack, Real.sq_sqrt h]
  field_simp

theorem eventually_log_ge (C : ℝ) : ∀ᶠ d : ℕ in atTop, C ≤ Real.log d :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C

theorem eventually_slack_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, slack d ≤ ε := by
  have h : Tendsto (fun d : ℕ => Real.log d / d) atTop (𝓝 0) := by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < ε ^ 2 by positivity))] with d hd
  exact Real.sqrt_le_iff.mpr ⟨hε.le, hd.le⟩

theorem slack_pos {d : ℕ} (hd : 1 ≤ Real.log d) : 0 < slack d := by
  have hd0 : 0 < (d : ℝ) := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hd; norm_num at hd
    · exact_mod_cast h
  exact Real.sqrt_pos.mpr (div_pos (by linarith) hd0)

/-- The exponential gain `exp(κ b d)` beats every power of `d`. -/
theorem eventually_pow_le_exp_slack (C : ℝ) (p : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ d : ℕ in atTop, C * (d : ℝ) ^ p ≤ Real.exp (κ * (d * slack d)) := by
  have hsqrt : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ => |C| * (x ^ (2 * p) * Real.exp (-κ * x))) atTop (𝓝 (|C| * 0)) := by
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * p)
    have h3 : Tendsto (fun x : ℝ => κ * x) atTop atTop := tendsto_id.const_mul_atTop hκ
    have h4 := (h2.comp h3).const_mul ((κ ^ (2 * p))⁻¹)
    rw [mul_zero] at h4
    refine (Tendsto.congr (fun x => ?_) h4).const_mul _
    simp only [Function.comp, mul_pow]
    rw [neg_mul]
    field_simp
  rw [mul_zero] at h1
  filter_upwards [(h1.comp hsqrt).eventually (gt_mem_nhds one_pos), eventually_log_ge 1,
    eventually_ge_atTop 1] with d hd hlog hd1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  simp only [Function.comp] at hd
  have h5 : Real.sqrt d ^ (2 * p) = (d : ℝ) ^ p := by rw [pow_mul, Real.sq_sqrt hd0.le]
  rw [h5, neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hd
  have h6 : Real.sqrt d ≤ d * slack d := by
    rw [Real.sqrt_le_left (by have := slack_nonneg d; positivity)]
    have := mul_slack_sq hd1
    nlinarith
  calc C * (d : ℝ) ^ p ≤ |C| * (d : ℝ) ^ p := by gcongr; exact le_abs_self C
    _ ≤ Real.exp (κ * Real.sqrt d) := hd.le
    _ ≤ _ := Real.exp_le_exp.mpr (by gcongr)

theorem eventually_pow_le_exp (C : ℝ) (p : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ d : ℕ in atTop, C * (d : ℝ) ^ p ≤ Real.exp (κ * d) := by
  filter_upwards [eventually_pow_le_exp_slack C p hκ, eventually_slack_le one_pos] with d h1 h2
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have : (d : ℝ) * slack d ≤ d * 1 := by gcongr
  rw [mul_one] at this
  gcongr

theorem exp_le_blockCount (ρ : ℝ) (d : ℕ) : Real.exp (ρ * d) ≤ blockCount ρ d := Nat.le_ceil _

theorem blockCount_le {ρ : ℝ} (hρ : 0 ≤ ρ) (d : ℕ) :
    (blockCount ρ d : ℝ) ≤ 2 * Real.exp (ρ * d) := by
  have h1 := Nat.ceil_lt_add_one (Real.exp_pos (ρ * d)).le
  have h2 : 1 ≤ Real.exp (ρ * d) := Real.one_le_exp (by positivity)
  rw [blockCount]
  linarith

theorem one_le_blockCount (ρ : ℝ) (d : ℕ) : 1 ≤ blockCount ρ d :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.exp_pos _)).ne'

theorem eventually_pow_le_blockCount (C : ℝ) (p : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ d : ℕ in atTop, C * (d : ℝ) ^ p ≤ blockCount ρ d := by
  filter_upwards [eventually_pow_le_exp C p hρ] with d hd
  exact hd.trans (exp_le_blockCount ρ d)

/-- The union bound over a net of matrices is absorbed by a failure probability that is
exponentially small in the number of blocks over a power of `d`. -/
theorem eventually_net_mul_exp_le (k q p : ℕ) (A : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ d : ℕ in atTop, A * (3 * (d : ℝ) ^ q) ^ (k * d) ^ 2 *
      Real.exp (-(blockCount ρ d / (2 * (d : ℝ) ^ p))) ≤ Real.exp (-(3 * (d : ℝ) ^ 3)) := by
  filter_upwards [eventually_pow_le_blockCount
      (2 * (|A| + (k : ℝ) ^ 2 * (3 + q) + 3)) (3 + p) hρ, eventually_ge_atTop 1] with d hc hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have h1 : A ≤ Real.exp |A| := by
    have := Real.add_one_le_exp |A|
    have := le_abs_self A
    linarith
  have h2 : (3 * (d : ℝ) ^ q) ≤ Real.exp ((3 + q) * d) := by
    have h3 : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
    have h4 : (3 : ℝ) ≤ Real.exp (3 * d) := by
      have := Real.add_one_le_exp (3 * (d : ℝ))
      linarith
    calc (3 * (d : ℝ) ^ q) ≤ Real.exp (3 * d) * Real.exp d ^ q := by gcongr
      _ = Real.exp ((3 + q) * d) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have h5 : (3 * (d : ℝ) ^ q) ^ (k * d) ^ 2 ≤ Real.exp ((k : ℝ) ^ 2 * (3 + q) * (d : ℝ) ^ 3) := by
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h6 : (|A| + (k : ℝ) ^ 2 * (3 + q) + 3) * (d : ℝ) ^ 3 ≤
      blockCount ρ d / (2 * (d : ℝ) ^ p) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) hc
    rw [pow_add]; ring
  calc A * (3 * (d : ℝ) ^ q) ^ (k * d) ^ 2 * Real.exp (-(blockCount ρ d / (2 * (d : ℝ) ^ p))) ≤
      Real.exp |A| * Real.exp ((k : ℝ) ^ 2 * (3 + q) * (d : ℝ) ^ 3) *
        Real.exp (-(blockCount ρ d / (2 * (d : ℝ) ^ p))) := by gcongr
    _ ≤ Real.exp (-(3 * (d : ℝ) ^ 3)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h7 : |A| ≤ |A| * (d : ℝ) ^ 3 := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hd1)
        linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
