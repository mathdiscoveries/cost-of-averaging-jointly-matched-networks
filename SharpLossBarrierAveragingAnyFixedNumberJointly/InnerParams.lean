/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Asymptotics
public import SharpLossBarrierAveragingAnyFixedNumberJointly.ListsMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The parameters of the matching in Section 3

The written proof uses `d^7` batches and rounds in steps of `d^(-8)`. Here there are `d^12` batches,
the steps are `d^(-3)`, and the codegree bound is `exp(-b d / 4)`. This file checks that all error
terms are small powers of `1/d`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Filter Topology

/-- The conditional bounds `H_s` of Section 3, with the value `1` for at most one shared entry. -/
def sharedBound (ρ : ℝ) (d s : ℕ) : ℝ :=
  if s ≤ 1 then 1 else Real.exp (d * ((s - 1) * ρ - slack d))

theorem sharedBound_nonneg (ρ : ℝ) (d s : ℕ) : 0 ≤ sharedBound ρ d s := by
  unfold sharedBound; split_ifs <;> positivity

/-- The length of the lists in one batch. -/
def batchSize (ρ : ℝ) (d : ℕ) : ℕ := blockCount ρ d / d ^ 12

/-- The codegree bound. -/
def codBound (d : ℕ) : ℝ := Real.exp (-(1 / 4 * (d * slack d)))

/-- The number of rounds. -/
def roundCount (d : ℕ) : ℕ := ⌈3 * (d : ℝ) ^ 3 * Real.log d⌉₊

theorem eventually_batchSize {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ d : ℕ in atTop,
    1 ≤ batchSize ρ d ∧ Real.exp (ρ * d) ≤ 2 * (d : ℝ) ^ 12 * batchSize ρ d := by
  filter_upwards [eventually_pow_le_blockCount 2 12 hρ, eventually_ge_atTop 1] with d hc hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdN : 0 < d ^ 12 := by positivity
  have h1 : 2 * d ^ 12 ≤ blockCount ρ d := by exact_mod_cast hc
  have h2 : 1 ≤ batchSize ρ d := by
    rw [batchSize, Nat.one_le_div_iff hdN]; omega
  refine ⟨h2, (exp_le_blockCount ρ d).trans ?_⟩
  have h3 := Nat.lt_div_mul_add (a := blockCount ρ d) hdN
  have h4 : blockCount ρ d ≤ 2 * d ^ 12 * batchSize ρ d := by
    rw [batchSize] at h2 ⊢
    nlinarith
  exact_mod_cast h4

/-- The number `ξ` of Section 3 is much smaller than the codegree bound. -/
theorem eventually_overlap_le (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ d : ℕ in atTop,
    (2 * (k : ℝ) ^ 2 + 2) * (d : ℝ) ^ 6 * overlap k (batchSize ρ d) (sharedBound ρ d) ≤
      codBound d := by
  filter_upwards [eventually_batchSize hρ, eventually_ge_atTop 1,
    eventually_pow_le_exp_slack ((2 * (k : ℝ) ^ 2 + 2) * (2 ^ k * 2 ^ k)) (12 * k + 6)
      (show (0 : ℝ) < 3 / 4 by norm_num)] with d hm hd hpow
  obtain ⟨hm1, hm2⟩ := hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hm0 : (0 : ℝ) < batchSize ρ d := by exact_mod_cast hm1
  set m := batchSize ρ d
  set b := slack d
  have h1 : ∀ A : Finset (Fin k), (if 2 ≤ A.card then
      sharedBound ρ d A.card / (m : ℝ) ^ (A.card - 1) else 0) ≤
      (2 * (d : ℝ) ^ 12) ^ k * Real.exp (-(d * b)) := by
    intro A
    split_ifs with hA
    · have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
      obtain ⟨t, ht⟩ : ∃ t, A.card = t + 1 := ⟨A.card - 1, by omega⟩
      rw [sharedBound, ite_eq_right (by omega), ht, Nat.add_sub_cancel,
        div_le_iff₀ (by positivity)]
      push_cast
      rw [add_sub_cancel_right]
      have h2 : Real.exp (d * (t * ρ - b)) = Real.exp (ρ * d) ^ t * Real.exp (-(d * b)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      have h3 : (1 : ℝ) ≤ 2 * (d : ℝ) ^ 12 := by
        have := one_le_pow₀ (n := 12) hd1
        linarith
      rw [h2]
      calc Real.exp (ρ * d) ^ t * Real.exp (-(d * b)) ≤
          (2 * (d : ℝ) ^ 12 * m) ^ t * Real.exp (-(d * b)) := by gcongr
        _ = (2 * (d : ℝ) ^ 12) ^ t * Real.exp (-(d * b)) * (m : ℝ) ^ t := by rw [mul_pow]; ring
        _ ≤ (2 * (d : ℝ) ^ 12) ^ k * Real.exp (-(d * b)) * (m : ℝ) ^ t := by
            gcongr
            omega
    · positivity
  have h4 : overlap k m (sharedBound ρ d) ≤
      2 ^ k * ((2 * (d : ℝ) ^ 12) ^ k * Real.exp (-(d * b))) := by
    refine (Finset.sum_le_sum fun A _ => h1 A).trans (le_of_eq ?_)
    simp
  calc (2 * (k : ℝ) ^ 2 + 2) * (d : ℝ) ^ 6 * overlap k m (sharedBound ρ d) ≤
      (2 * (k : ℝ) ^ 2 + 2) * (d : ℝ) ^ 6 *
        (2 ^ k * ((2 * (d : ℝ) ^ 12) ^ k * Real.exp (-(d * b)))) := by gcongr
    _ = (2 * (k : ℝ) ^ 2 + 2) * (2 ^ k * 2 ^ k) * (d : ℝ) ^ (12 * k + 6) *
        Real.exp (-(d * b)) := by rw [mul_pow, pow_add, pow_mul]; ring
    _ ≤ Real.exp (3 / 4 * (d * b)) * Real.exp (-(d * b)) := by gcongr
    _ = codBound d := by
        rw [← Real.exp_add]
        change _ = Real.exp (-(1 / 4 * (d * b)))
        ring_nf

/-- The error terms of the rounding theorem. -/
theorem eventually_rounding_error (k : ℕ) : ∀ᶠ d : ℕ in atTop,
    codBound d * ((1 - 1 / (d : ℝ) ^ 3)⁻¹) ^ (k * roundCount d) ≤ 1 ∧
    1 / (d : ℝ) ^ 3 + (1 - 1 / (d : ℝ) ^ 3) ^ roundCount d +
      Real.sqrt (codBound d * ((1 - 1 / (d : ℝ) ^ 3)⁻¹) ^ (k * roundCount d)) / (1 / (d : ℝ) ^ 3) ≤
        3 / (d : ℝ) ^ 3 := by
  filter_upwards [eventually_ge_atTop 2, eventually_pow_le_exp_slack (Real.exp (2 * k))
    (6 * k + 12) (show (0 : ℝ) < 1 / 4 by norm_num)] with d hd hpow
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (1 : ℝ) ≤ d := by linarith
  set η : ℝ := 1 / (d : ℝ) ^ 3 with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ 1 / 2 := by
    rw [hη]
    refine one_div_le_one_div_of_le two_pos ?_
    calc (2 : ℝ) ≤ d := hd2
      _ ≤ (d : ℝ) ^ 3 := le_self_pow₀ hd1 (by norm_num)
  set R := roundCount d with hR
  have hR1 : 3 * Real.log d ≤ η * R := by
    have h1 : 3 * (d : ℝ) ^ 3 * Real.log d ≤ R := Nat.le_ceil _
    rw [hη, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hR2 : η * R ≤ 3 * Real.log d + 1 := by
    have hlog : 0 ≤ Real.log d := Real.log_nonneg hd1
    have h1 : (R : ℝ) ≤ 3 * (d : ℝ) ^ 3 * Real.log d + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    rw [hη, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have := one_le_pow₀ (n := 3) hd1
    nlinarith
  have hinv : (1 - η)⁻¹ ≤ Real.exp (2 * η) := by
    have h1 : (1 - η)⁻¹ ≤ 1 + 2 * η := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    linarith [Real.add_one_le_exp (2 * η)]
  have hgrow : ((1 - η)⁻¹) ^ (k * R) ≤ Real.exp (2 * k) * (d : ℝ) ^ (6 * k) := by
    have h0 : 0 ≤ (1 - η)⁻¹ := inv_nonneg.mpr (by linarith)
    calc ((1 - η)⁻¹) ^ (k * R) ≤ Real.exp (2 * η) ^ (k * R) := pow_le_pow_left₀ h0 hinv _
      _ = Real.exp (2 * k * (η * R)) := by
          rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (2 * k * (3 * Real.log d + 1)) := by gcongr
      _ = Real.exp (2 * k) * (d : ℝ) ^ (6 * k) := by
          have h1 : (d : ℝ) ^ (6 * k) = Real.exp ((6 * k : ℕ) * Real.log d) := by
            rw [Real.exp_nat_mul, Real.exp_log hd0]
          rw [h1, ← Real.exp_add]; push_cast; ring_nf
  have hprod : codBound d * ((1 - η)⁻¹) ^ (k * R) ≤ 1 / (d : ℝ) ^ 12 := by
    rw [le_div_iff₀ (by positivity)]
    calc codBound d * ((1 - η)⁻¹) ^ (k * R) * (d : ℝ) ^ 12 ≤
        codBound d * (Real.exp (2 * k) * (d : ℝ) ^ (6 * k)) * (d : ℝ) ^ 12 := by
          have : 0 ≤ codBound d := (Real.exp_pos _).le
          gcongr
      _ = codBound d * (Real.exp (2 * k) * (d : ℝ) ^ (6 * k + 12)) := by rw [pow_add]; ring
      _ ≤ codBound d * Real.exp (1 / 4 * (d * slack d)) := by
          have : 0 ≤ codBound d := (Real.exp_pos _).le
          gcongr
      _ = 1 := by rw [codBound, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsqrt : Real.sqrt (codBound d * ((1 - η)⁻¹) ^ (k * R)) ≤ 1 / (d : ℝ) ^ 6 := by
    rw [Real.sqrt_le_left (by positivity)]
    refine hprod.trans (le_of_eq ?_)
    rw [div_pow, one_pow, ← pow_mul]
  refine ⟨hprod.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ hd1)), ?_⟩
  have h1 : (1 - η) ^ R ≤ 1 / (d : ℝ) ^ 3 := by
    calc (1 - η) ^ R ≤ Real.exp (-η) ^ R :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-η)]) _
      _ = Real.exp (-(η * R)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(3 * Real.log d)) := by gcongr
      _ = 1 / (d : ℝ) ^ 3 := by
          rw [Real.exp_neg, one_div, show 3 * Real.log d = (3 : ℕ) * Real.log d by norm_num,
            Real.exp_nat_mul, Real.exp_log hd0]
  have h2 : Real.sqrt (codBound d * ((1 - η)⁻¹) ^ (k * R)) / η ≤ 1 / (d : ℝ) ^ 3 := by
    rw [div_le_iff₀ hη0]
    refine hsqrt.trans (le_of_eq ?_)
    rw [hη]; field_simp
  have h3 : 3 / (d : ℝ) ^ 3 = η + 1 / (d : ℝ) ^ 3 + 1 / (d : ℝ) ^ 3 := by rw [hη]; ring
  rw [h3]
  linarith

/-- The union bound over the entries, the row positions and a net of targets. -/
theorem eventually_entry_union_le (k : ℕ) : ∀ᶠ d : ℕ in atTop,
    (3 * (d : ℝ) ^ 3) ^ (k * d) ^ 2 * (4 * (k * d : ℝ) ^ 2 * d * Real.exp (-((d : ℝ) ^ 6 / 2))) ≤
      Real.exp (-(3 * (d : ℝ) ^ 3)) := by
  filter_upwards [eventually_ge_atTop (2 * (4 * k ^ 2 + 3 + 6 * k ^ 2 + 3) + 1)] with d hd
  have hd' : (2 * (4 * (k : ℝ) ^ 2 + 3 + 6 * (k : ℝ) ^ 2 + 3) + 1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by nlinarith [sq_nonneg (k : ℝ)]
  have hd0 : (0 : ℝ) < d := by linarith
  have h2 : (3 * (d : ℝ) ^ 3) ≤ Real.exp (6 * d) := by
    have h3 : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
    have h4 : (3 : ℝ) ≤ Real.exp (3 * d) := by
      have := Real.add_one_le_exp (3 * (d : ℝ))
      linarith
    calc (3 * (d : ℝ) ^ 3) ≤ Real.exp (3 * d) * Real.exp d ^ 3 := by gcongr
      _ = Real.exp (6 * d) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have h5 : (3 * (d : ℝ) ^ 3) ^ (k * d) ^ 2 ≤ Real.exp (6 * (k : ℝ) ^ 2 * (d : ℝ) ^ 3) := by
    refine (pow_le_pow_left₀ (by positivity) h2 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h6 : 4 * (k * d : ℝ) ^ 2 * d ≤ Real.exp ((4 * (k : ℝ) ^ 2) * (d : ℝ) ^ 3) := by
    have := Real.add_one_le_exp ((4 * (k : ℝ) ^ 2) * (d : ℝ) ^ 3)
    have h7 : 4 * (k * d : ℝ) ^ 2 * d = (4 * (k : ℝ) ^ 2) * (d : ℝ) ^ 3 := by ring
    linarith
  calc _ ≤ Real.exp (6 * (k : ℝ) ^ 2 * (d : ℝ) ^ 3) *
        (Real.exp ((4 * (k : ℝ) ^ 2) * (d : ℝ) ^ 3) * Real.exp (-((d : ℝ) ^ 6 / 2))) := by gcongr
    _ ≤ Real.exp (-(3 * (d : ℝ) ^ 3)) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h8 : (d : ℝ) ^ 6 = (d : ℝ) ^ 3 * (d : ℝ) ^ 3 := by ring
        have h9 : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ hd1 (by norm_num)
        have h10 : 0 < (d : ℝ) ^ 3 := by positivity
        rw [h8]
        nlinarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
