/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The depth threshold

In terms of the agreement `u`, the second derivative of the cost `h_(k,L)` has the sign of

`u / (1 - u) + k u / (k u - 1) + L u ^ L / (1 - u ^ L) - L`,

which is the function `turn` below with its fractions split. This file finds that sign. Below the
threshold depth it is positive on `(1/k, 1)`. From the threshold depth on, it is negative exactly
between two points. Section 7 of the written proof finds the sign from tangent lines
of the whole function at rational points. Here every fraction gets its own tangent line, so the
function is not differentiated.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Set

/-- The function whose sign is the sign of `h_(k,L)''`, after cancelling constants. -/
def turn (k L : ℕ) (u : ℝ) : ℝ :=
  1 / (1 - u) + 1 / (k * u - 1) + L / (1 - u ^ L) - 2 * L

section Basic

variable {k L : ℕ} {u : ℝ}

theorem mul_sub_one_pos (hk : 2 ≤ k) (hu : 1 / (k : ℝ) < u) : 0 < k * u - 1 := by
  have := two_le_cast hk
  rw [div_lt_iff₀' (by linarith)] at hu
  linarith

theorem one_sub_pow_pos (hL : 1 ≤ L) (h0 : 0 ≤ u) (h1 : u < 1) : 0 < 1 - u ^ L := by
  have := pow_lt_one₀ h0 h1 (by omega : L ≠ 0)
  linarith

/-- The tangent line of `1/x` at `y` lies below the graph. -/
theorem tangent_le_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 2 / y - x / y ^ 2 ≤ 1 / x := by
  have h : 1 / x - (2 / y - x / y ^ 2) = (x - y) ^ 2 / (x * y ^ 2) := by field_simp; ring
  have h2 : 0 ≤ (x - y) ^ 2 / (x * y ^ 2) := by positivity
  linarith

/-- The tangent line of `x ^ (n + 1)` at `v` lies below the graph. -/
theorem tangent_le_pow {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) (n : ℕ) :
    v ^ (n + 1) + (n + 1) * v ^ n * (x - v) ≤ x ^ (n + 1) := by
  have h := one_add_mul_le_pow (a := x / v - 1) (by have := div_nonneg hx hv.le; linarith) (n + 1)
  have h2 : (1 + (x / v - 1)) ^ (n + 1) = x ^ (n + 1) / v ^ (n + 1) := by
    rw [add_sub_cancel, div_pow]
  rw [h2, le_div_iff₀ (by positivity)] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  field_simp
  ring

/-- The sign function decreases in the number of models. -/
theorem turn_anti_models {k' : ℕ} (hk : 2 ≤ k) (hkk : k ≤ k') (hu : 1 / (k : ℝ) < u) :
    turn k' L u ≤ turn k L u := by
  have h1 := mul_sub_one_pos hk hu
  have h2 : (k : ℝ) ≤ k' := by exact_mod_cast hkk
  have h3 := (inv_models_pos hk).trans hu
  have h4 : 1 / ((k' : ℝ) * u - 1) ≤ 1 / (k * u - 1) :=
    one_div_le_one_div_of_le h1 (by nlinarith)
  unfold turn
  linarith

theorem turn_succ_le (hL : 1 ≤ L) (h0 : 0 < u) (h1 : u < 1) : turn k (L + 1) u ≤ turn k L u := by
  have ha := one_sub_pow_pos hL h0.le h1
  have hb := one_sub_pow_pos (show 1 ≤ L + 1 by omega) h0.le h1
  have hB := tangent_le_pow h0.le one_pos L
  simp only [one_pow, mul_one] at hB
  have hp : 0 < u ^ L := pow_pos h0 L
  have key : ((L + 1 : ℕ) : ℝ) / (1 - u ^ (L + 1)) ≤ L / (1 - u ^ L) + 1 := by
    rw [div_add_one ha.ne', div_le_div_iff₀ hb ha]
    push_cast
    have := mul_nonneg hp.le (sub_nonneg.mpr hB)
    have e : u ^ (L + 1) = u ^ L * u := pow_succ u L
    rw [e] at this ⊢
    nlinarith
  unfold turn
  push_cast at key ⊢
  linarith

/-- The sign function decreases in the depth. -/
theorem turn_anti_depth {L' : ℕ} (hL : 1 ≤ L) (hLL : L ≤ L') (h0 : 0 < u) (h1 : u < 1) :
    turn k L' u ≤ turn k L u := by
  induction L', hLL using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (turn_succ_le (by omega) h0 h1).trans ih

/-- A lower bound for the sign function that is linear in `u`, from tangent lines at `v`. -/
theorem linear_le_turn (hk : 2 ≤ k) (n : ℕ) (hu : 1 / (k : ℝ) < u) (h1 : u < 1) {v : ℝ}
    (hv : 1 / (k : ℝ) < v) (hv1 : v < 1) :
    (2 / (1 - v) - (1 - u) / (1 - v) ^ 2) + (2 / (k * v - 1) - (k * u - 1) / (k * v - 1) ^ 2) +
      (n + 1) * (2 / (1 - v ^ (n + 1)) -
        (1 - (v ^ (n + 1) + (n + 1) * v ^ n * (u - v))) / (1 - v ^ (n + 1)) ^ 2) - 2 * (n + 1)
      ≤ turn k (n + 1) u := by
  have h0 := (inv_models_pos hk).trans hu
  have hv0 := (inv_models_pos hk).trans hv
  have hn : 1 ≤ n + 1 := by omega
  have a1 := tangent_le_inv (sub_pos.mpr h1) (sub_pos.mpr hv1)
  have a2 := tangent_le_inv (mul_sub_one_pos hk hu) (mul_sub_one_pos hk hv)
  have hy := one_sub_pow_pos hn hv0.le hv1
  have a3 := tangent_le_inv (one_sub_pow_pos hn h0.le h1) hy
  have a4 := tangent_le_pow h0.le hv0 n
  have a5 : (1 - u ^ (n + 1)) / (1 - v ^ (n + 1)) ^ 2 ≤
      (1 - (v ^ (n + 1) + (n + 1) * v ^ n * (u - v))) / (1 - v ^ (n + 1)) ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have a6 := mul_le_mul_of_nonneg_left ((sub_le_sub_left a5 _).trans a3)
    (show (0 : ℝ) ≤ n + 1 by positivity)
  unfold turn
  push_cast
  rw [mul_one_div] at a6
  linarith

end Basic

/-! ## Below the threshold -/

section Below

variable {u : ℝ}

theorem turn_two_six_pos (hu : 1 / ((2 : ℕ) : ℝ) < u) (h1 : u < 1) : 0 < turn 2 6 u := by
  have h := linear_le_turn le_rfl 5 hu h1 (v := 11 / 16) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ h
  norm_num at hu ⊢
  linarith

theorem turn_three_four_pos (hu : 1 / ((3 : ℕ) : ℝ) < u) (h1 : u < 1) : 0 < turn 3 4 u := by
  have h := linear_le_turn (by norm_num) 3 hu h1 (v := 6 / 11) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ h
  norm_num at hu ⊢
  linarith

theorem turn_four_three_pos (hu : 1 / ((4 : ℕ) : ℝ) < u) (h1 : u < 1) : 0 < turn 4 3 u := by
  have h := linear_le_turn (by norm_num) 2 hu h1 (v := 5 / 11) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ h
  norm_num at hu ⊢
  linarith

theorem turn_eleven_two_pos (hu : 1 / ((11 : ℕ) : ℝ) < u) (h1 : u < 1) : 0 < turn 11 2 u := by
  have h := linear_le_turn (by norm_num) 1 hu h1 (v := 4 / 15) (by norm_num) (by norm_num)
  refine lt_of_lt_of_le ?_ h
  norm_num at hu ⊢
  linarith

/-- Below the threshold depth the second derivative of the cost is positive. The four pairs above
cover the other pairs by monotonicity in `k` and `L`. -/
theorem turn_pos {k L : ℕ} (hk : 2 ≤ k) (hL : 2 ≤ L) (h : L < thresholdDepth k)
    (hu : 1 / (k : ℝ) < u) (h1 : u < 1) : 0 < turn k L u := by
  have h0 := (inv_models_pos hk).trans hu
  unfold thresholdDepth at h
  split_ifs at h with h2 h3 h4 h5
  · subst h2
    exact (turn_two_six_pos hu h1).trans_le (turn_anti_depth (by omega) (by omega) h0 h1)
  · subst h3
    exact (turn_three_four_pos hu h1).trans_le (turn_anti_depth (by omega) (by omega) h0 h1)
  · subst h4
    exact (turn_four_three_pos hu h1).trans_le (turn_anti_depth (by omega) (by omega) h0 h1)
  · obtain rfl : L = 2 := by omega
    have hle : 1 / ((11 : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
      one_div_le_one_div_of_le (by have := two_le_cast hk; linarith) (by exact_mod_cast h5)
    exact (turn_eleven_two_pos (hle.trans_lt hu) h1).trans_le (turn_anti_models hk h5 hu)
  · omega

end Below

/-! ## From the threshold on -/

section Above

theorem exists_turn_neg_aux {k L k₀ L₀ : ℕ} (hk₀ : 2 ≤ k₀) (hL₀ : 1 ≤ L₀) (hk : k₀ ≤ k)
    (hL : L₀ ≤ L) {v : ℝ} (hv : 1 / (k₀ : ℝ) < v) (hv1 : v < 1) (h : turn k₀ L₀ v < 0) :
    ∃ v ∈ Ioo (1 / (k : ℝ)) 1, turn k L v < 0 := by
  have hle : 1 / (k : ℝ) ≤ 1 / (k₀ : ℝ) :=
    one_div_le_one_div_of_le (by have := two_le_cast hk₀; linarith) (by exact_mod_cast hk)
  exact ⟨v, ⟨hle.trans_lt hv, hv1⟩, ((turn_anti_models hk₀ hk hv).trans
    (turn_anti_depth hL₀ hL ((inv_models_pos hk₀).trans hv) hv1)).trans_lt h⟩

/-- From the threshold depth on, the second derivative of the cost is negative somewhere. -/
theorem exists_turn_neg {k L : ℕ} (hk : 2 ≤ k) (h : thresholdDepth k ≤ L) :
    ∃ v ∈ Ioo (1 / (k : ℝ)) 1, turn k L v < 0 := by
  unfold thresholdDepth at h
  split_ifs at h with h2 h3 h4 h5
  · exact exists_turn_neg_aux (k₀ := 2) (L₀ := 7) (v := 2 / 3) (by omega) (by omega) hk h
      (by norm_num) (by norm_num) (by norm_num [turn])
  · exact exists_turn_neg_aux (k₀ := 3) (L₀ := 5) (v := 1 / 2) (by omega) (by omega) h3.ge h
      (by norm_num) (by norm_num) (by norm_num [turn])
  · exact exists_turn_neg_aux (k₀ := 4) (L₀ := 4) (v := 1 / 2) (by omega) (by omega) h4.ge h
      (by norm_num) (by norm_num) (by norm_num [turn])
  · exact exists_turn_neg_aux (k₀ := 5) (L₀ := 3) (v := 2 / 5) (by omega) (by omega) (by omega) h
      (by norm_num) (by norm_num) (by norm_num [turn])
  · exact exists_turn_neg_aux (k₀ := 12) (L₀ := 2) (v := 1 / 4) (by omega) (by omega) (by omega) h
      (by norm_num) (by norm_num) (by norm_num [turn])

theorem inv_combo_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : 1 / (a * x + b * y) ≤ a * (1 / x) + b * (1 / y) := by
  have hz : 0 < a * x + b * y := by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using hy
    · have := mul_pos ha hx
      have := mul_nonneg hb hy.le
      linarith
  set z := a * x + b * y with hzdef
  have h1 := mul_le_mul_of_nonneg_left (tangent_le_inv hx hz) ha
  have h2 := mul_le_mul_of_nonneg_left (tangent_le_inv hy hz) hb
  have h3 : a * (2 / z - x / z ^ 2) + b * (2 / z - y / z ^ 2) = 1 / z := by
    have : a * (2 / z - x / z ^ 2) + b * (2 / z - y / z ^ 2) =
        (a + b) * (2 / z) - (a * x + b * y) / z ^ 2 := by ring
    rw [this, hab, ← hzdef]
    field_simp
    ring
  linarith

variable {k L : ℕ}

/-- Convexity of the sign function. It is why the second derivative of the cost changes sign at
most twice. -/
theorem turn_convexOn (hk : 2 ≤ k) (hL : 1 ≤ L) : ConvexOn ℝ (Ioo (1 / (k : ℝ)) 1) (turn k L) := by
  refine ⟨convex_Ioo _ _, fun x hx y hy a b ha hb hab => ?_⟩
  have hx0 := (inv_models_pos hk).trans hx.1
  have hy0 := (inv_models_pos hk).trans hy.1
  have hz := convex_Ioo (1 / (k : ℝ)) 1 hx hy ha hb hab
  simp only [smul_eq_mul] at hz ⊢
  have hz0 := (inv_models_pos hk).trans hz.1
  have a1 := inv_combo_le (sub_pos.mpr hx.2) (sub_pos.mpr hy.2) ha hb hab
  have a2 := inv_combo_le (mul_sub_one_pos hk hx.1) (mul_sub_one_pos hk hy.1) ha hb hab
  have a3 := inv_combo_le (one_sub_pow_pos hL hx0.le hx.2) (one_sub_pow_pos hL hy0.le hy.2)
    ha hb hab
  have e1 : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by linear_combination hab
  have e2 : a * (k * x - 1) + b * (k * y - 1) = k * (a * x + b * y) - 1 := by
    linear_combination -hab
  have hp := (convexOn_pow L).2 hx0.le hy0.le ha hb hab
  simp only [smul_eq_mul] at hp
  have hq := one_sub_pow_pos hL hz0.le hz.2
  have a4 : 1 / (1 - (a * x + b * y) ^ L) ≤ 1 / (a * (1 - x ^ L) + b * (1 - y ^ L)) := by
    have e : a * (1 - x ^ L) + b * (1 - y ^ L) = 1 - (a * x ^ L + b * y ^ L) := by
      linear_combination hab
    have hpos : 0 < a * (1 - x ^ L) + b * (1 - y ^ L) := by
      have p1 := one_sub_pow_pos hL hx0.le hx.2
      have p2 := one_sub_pow_pos hL hy0.le hy.2
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using p2
      · have := mul_pos ha p1
        have := mul_nonneg hb p2.le
        linarith
    exact one_div_le_one_div_of_le hpos (by rw [e]; linarith)
  have a5 := mul_le_mul_of_nonneg_left (a4.trans a3) (Nat.cast_nonneg (α := ℝ) L)
  rw [e1] at a1
  rw [e2] at a2
  have e3 : (L : ℝ) / (1 - (a * x + b * y) ^ L) = L * (1 / (1 - (a * x + b * y) ^ L)) := by ring
  have e4 : a * turn k L x + b * turn k L y = (a * (1 / (1 - x)) + b * (1 / (1 - y))) +
      (a * (1 / (k * x - 1)) + b * (1 / (k * y - 1))) +
      L * (a * (1 / (1 - x ^ L)) + b * (1 / (1 - y ^ L))) - 2 * L := by
    unfold turn
    linear_combination (-(2 * L : ℝ)) * hab
  rw [e4]
  unfold turn
  rw [e3]
  linarith

theorem turn_continuousOn (hk : 2 ≤ k) (hL : 1 ≤ L) :
    ContinuousOn (turn k L) (Ioo (1 / (k : ℝ)) 1) := by
  intro x hx
  have hx0 := (inv_models_pos hk).trans hx.1
  have h1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have h2 : (k : ℝ) * x - 1 ≠ 0 := (mul_sub_one_pos hk hx.1).ne'
  have h3 : 1 - x ^ L ≠ 0 := (one_sub_pow_pos hL hx0.le hx.2).ne'
  apply ContinuousAt.continuousWithinAt
  unfold turn
  fun_prop (disch := assumption)

/-- The sign function is positive close to both ends of `(1/k, 1)`. -/
theorem turn_pos_of_near (hk : 2 ≤ k) (hL : 1 ≤ L) {u : ℝ} (hu : u ∈ Ioo (1 / (k : ℝ)) 1)
    (h : 2 * L * (k * u - 1) ≤ 1 ∨ 2 * L * (1 - u) ≤ 1) : 0 < turn k L u := by
  have h0 := (inv_models_pos hk).trans hu.1
  have h1 : 0 < 1 - u := sub_pos.mpr hu.2
  have h2 := mul_sub_one_pos hk hu.1
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h3 : 0 < L / (1 - u ^ L) := div_pos hL' (one_sub_pow_pos hL h0.le hu.2)
  have h4 := one_div_pos.mpr h1
  have h5 := one_div_pos.mpr h2
  unfold turn
  rcases h with h | h
  · have := (le_div_iff₀ h2).mpr h
    linarith
  · have := (le_div_iff₀ h1).mpr h
    linarith

/-- From the threshold depth on, the second derivative of the cost is positive, negative and
positive on three intervals. -/
theorem exists_turn_signs (hk : 2 ≤ k) (hL : 1 ≤ L) (h : thresholdDepth k ≤ L) :
    ∃ a b : ℝ, 1 / (k : ℝ) < a ∧ a < b ∧ b < 1 ∧ (∀ u ∈ Ioo (1 / (k : ℝ)) a, 0 < turn k L u) ∧
      (∀ u ∈ Ioo a b, turn k L u < 0) ∧ ∀ u ∈ Ioo b 1, 0 < turn k L u := by
  obtain ⟨v, hv, hneg⟩ := exists_turn_neg hk h
  have hK := two_le_cast hk
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hpos : 0 < 1 / (2 * (L : ℝ)) := by positivity
  have hcont := turn_continuousOn hk hL
  -- the point to the left of `v`
  obtain ⟨p, hp, hpv, hp0⟩ : ∃ p ∈ Ioo (1 / (k : ℝ)) 1, p ≤ v ∧ 0 < turn k L p := by
    have hm : min v ((1 + 1 / (2 * (L : ℝ))) / k) ∈ Ioo (1 / (k : ℝ)) 1 :=
      ⟨lt_min hv.1 (div_lt_div_of_pos_right (by linarith) (by linarith)),
        (min_le_left _ _).trans_lt hv.2⟩
    refine ⟨_, hm, min_le_left _ _, turn_pos_of_near hk hL hm (Or.inl ?_)⟩
    have h1 := min_le_right v ((1 + 1 / (2 * (L : ℝ))) / k)
    rw [le_div_iff₀' (by linarith)] at h1
    calc 2 * (L : ℝ) * _ ≤ 2 * L * (1 / (2 * L)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp
  -- the point to the right of `v`
  obtain ⟨q, hq, hvq, hq0⟩ : ∃ q ∈ Ioo (1 / (k : ℝ)) 1, v ≤ q ∧ 0 < turn k L q := by
    have hm : max v (1 - 1 / (2 * (L : ℝ))) ∈ Ioo (1 / (k : ℝ)) 1 :=
      ⟨hv.1.trans_le (le_max_left _ _), max_lt hv.2 (by linarith)⟩
    refine ⟨_, hm, le_max_left _ _, turn_pos_of_near hk hL hm (Or.inr ?_)⟩
    have h1 := le_max_right v (1 - 1 / (2 * (L : ℝ)))
    calc 2 * (L : ℝ) * _ ≤ 2 * L * (1 / (2 * L)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 := by field_simp
  obtain ⟨a, ha, ha0⟩ := intermediate_value_Icc' hpv
    (hcont.mono fun x hx => ⟨hp.1.trans_le hx.1, hx.2.trans_lt hv.2⟩) ⟨hneg.le, hp0.le⟩
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc hvq
    (hcont.mono fun x hx => ⟨hv.1.trans_le hx.1, hx.2.trans_lt hq.2⟩) ⟨hneg.le, hq0.le⟩
  have hav : a < v := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  have hvb : v < b := lt_of_le_of_ne hb.1 (by rintro rfl; linarith)
  have ha1 : 1 / (k : ℝ) < a := hp.1.trans_le ha.1
  have hb1 : b < 1 := hb.2.trans_lt hq.2
  have hconv := turn_convexOn hk hL
  -- convexity between two points, one of them `v`
  have key : ∀ x ∈ Ioo (1 / (k : ℝ)) 1, turn k L x ≤ 0 → ∀ y ∈ openSegment ℝ x v,
      turn k L y < 0 := by
    rintro x hx hx0 y ⟨s, t, hs, ht, hst, rfl⟩
    have h1 := hconv.2 hx hv hs.le ht.le hst
    simp only [smul_eq_mul] at h1 ⊢
    have h2 := mul_nonneg hs.le (neg_nonneg.mpr hx0)
    have h3 := mul_pos ht (neg_pos.mpr hneg)
    linarith
  refine ⟨a, b, ha1, hav.trans hvb, hb1, ?_, ?_, ?_⟩
  · intro u hu
    by_contra hcon
    have := key u ⟨hu.1, hu.2.trans (hav.trans hv.2)⟩ (not_lt.mp hcon) a
      (by rw [openSegment_eq_Ioo (hu.2.trans hav)]; exact ⟨hu.2, hav⟩)
    linarith
  · intro u hu
    rcases lt_trichotomy u v with h | rfl | h
    · exact key a ⟨ha1, hav.trans hv.2⟩ ha0.le u
        (by rw [openSegment_eq_Ioo hav]; exact ⟨hu.1, h⟩)
    · exact hneg
    · exact key b ⟨hv.1.trans hvb, hb1⟩ hb0.le u
        (by rw [openSegment_symm, openSegment_eq_Ioo hvb]; exact ⟨h, hu.2⟩)
  · intro u hu
    by_contra hcon
    have := key u ⟨hv.1.trans (hvb.trans hu.1), hu.2⟩ (not_lt.mp hcon) b
      (by rw [openSegment_symm, openSegment_eq_Ioo (hvb.trans hu.1)]; exact ⟨hvb, hu.1⟩)
    linarith

end Above

end SharpLossBarrierAveragingAnyFixedNumberJointly
