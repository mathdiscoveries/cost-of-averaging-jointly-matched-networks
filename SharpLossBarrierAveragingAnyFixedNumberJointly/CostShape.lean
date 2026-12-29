/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Shape
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Threshold
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The derivative of the cost

The derivative of `h_(k,L)` at a rate `r > 0`, written in the agreement `u = J_k⁻¹(r)`, and its
monotonicity on the intervals found in `Threshold.lean`. This gives the convex shape below the
threshold depth and the convex, concave, convex shape from the threshold depth on, as in Section 7
of the written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Set Filter Topology

/-- The size of the slope of the cost `h_(k,L)` at the rate `J_k(u)`. -/
def speed (k L : ℕ) (u : ℝ) : ℝ :=
  4 * L * (k - 1) * (u ^ L * (1 - u) * (1 - u ^ L)) / (k * u - 1)

variable {k L : ℕ}

theorem image_rateInv (hk : 2 ≤ k) : rateInv k '' Ici 0 = Ico (1 / (k : ℝ)) 1 := by
  refine Subset.antisymm ?_ fun u hu => ⟨rate k u, rate_nonneg hk hu, rateInv_rate hk hu⟩
  rintro _ ⟨r, hr, rfl⟩
  exact rateInv_mem hk hr

theorem inv_models_lt_rateInv (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) : 1 / (k : ℝ) < rateInv k r := by
  rw [← rateInv_zero_eq hk]
  exact rateInv_strictMonoOn hk self_mem_Ici hr.le hr

theorem continuousAt_rateInv (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) : ContinuousAt (rateInv k) r := by
  refine (rateInv_strictMonoOn hk).continuousAt_of_image_mem_nhds (Ici_mem_nhds hr) ?_
  rw [image_rateInv hk]
  exact Ico_mem_nhds (inv_models_lt_rateInv hk hr) (rateInv_mem hk hr.le).2

theorem continuousOn_rateInv (hk : 2 ≤ k) : ContinuousOn (rateInv k) (Ici 0) := by
  intro r hr
  rcases (mem_Ici.mp hr).eq_or_lt with rfl | h
  · refine (rateInv_strictMonoOn hk).continuousWithinAt_right_of_image_mem_nhdsWithin
      self_mem_nhdsWithin ?_
    rw [image_rateInv hk, rateInv_zero_eq hk]
    exact Ico_mem_nhdsGE (inv_models_lt_one hk)
  · exact (continuousAt_rateInv hk h).continuousWithinAt

theorem continuousOn_cost (hk : 2 ≤ k) : ContinuousOn (cost k L) (Ici 0) :=
  (continuousOn_const.sub ((continuousOn_rateInv hk).pow L)).pow 2

theorem hasDerivAt_rateInv (hk : 2 ≤ k) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rateInv k) ((k * rateInv k r - 1) /
      (2 * (k - 1) * rateInv k r * (1 - rateInv k r)))⁻¹ r := by
  have hu := inv_models_lt_rateInv hk hr
  have hu1 := (rateInv_mem hk hr.le).2
  have hu0 := (inv_models_pos hk).trans hu
  have hK := two_le_cast hk
  refine HasDerivAt.of_local_left_inverse (continuousAt_rateInv hk hr)
    (hasDerivAt_rate hk hu0 hu1) ?_ ?_
  · have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
    exact div_ne_zero (mul_sub_one_pos hk hu).ne'
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) hu0.ne') (sub_pos.mpr hu1).ne')
  · filter_upwards [lt_mem_nhds hr] with y hy using rate_rateInv hk hy.le

/-- The chain rule for the cost, in the variable `u`. -/
theorem hasDerivAt_cost (hk : 2 ≤ k) (hL : 1 ≤ L) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (cost k L) (-speed k L (rateInv k r)) r := by
  have hu := inv_models_lt_rateInv hk hr
  have hu1 := (rateInv_mem hk hr.le).2
  have hu0 := (inv_models_pos hk).trans hu
  have hK := two_le_cast hk
  have h := (((hasDerivAt_rateInv hk hr).pow L).const_sub 1).pow 2
  refine HasDerivAt.congr_deriv (f := cost k L) h ?_
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  simp only [Pi.pow_apply]
  generalize rateInv k r = u at *
  have h1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h2 := (mul_sub_one_pos hk hu).ne'
  have h3 := (sub_pos.mpr hu1).ne'
  unfold speed
  simp only [Nat.add_sub_cancel, inv_div]
  push_cast
  field_simp
  ring

theorem speed_pos (hk : 2 ≤ k) (hL : 1 ≤ L) {u : ℝ} (hu : u ∈ Ioo (1 / (k : ℝ)) 1) :
    0 < speed k L u := by
  have h0 := (inv_models_pos hk).trans hu.1
  have h1 := mul_sub_one_pos hk hu.1
  have h2 := one_sub_pow_pos hL h0.le hu.2
  have h3 := sub_pos.mpr hu.2
  have h4 : (0 : ℝ) < k - 1 := by linarith [two_le_cast hk]
  have h5 : (0 : ℝ) < L := by exact_mod_cast hL
  unfold speed
  positivity

/-! ## Monotonicity of the slope -/

/-- The logarithm of the slope, up to a constant. -/
def logSpeed (k L : ℕ) (u : ℝ) : ℝ :=
  L * Real.log u + Real.log (1 - u) + Real.log (1 - u ^ L) - Real.log (k * u - 1)

theorem speed_eq_exp (hk : 2 ≤ k) (hL : 1 ≤ L) {u : ℝ} (hu : u ∈ Ioo (1 / (k : ℝ)) 1) :
    speed k L u = 4 * L * (k - 1) * Real.exp (logSpeed k L u) := by
  have h0 := (inv_models_pos hk).trans hu.1
  unfold speed logSpeed
  rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log h0,
    Real.exp_log (sub_pos.mpr hu.2), Real.exp_log (one_sub_pow_pos hL h0.le hu.2),
    Real.exp_log (mul_sub_one_pos hk hu.1)]
  ring

/-- The link between the slope of the cost and the sign function `turn`. -/
theorem hasDerivAt_logSpeed (hk : 2 ≤ k) (hL : 1 ≤ L) {u : ℝ} (hu : u ∈ Ioo (1 / (k : ℝ)) 1) :
    HasDerivAt (logSpeed k L) (-(turn k L u / u)) u := by
  have h0 := (inv_models_pos hk).trans hu.1
  have h1 := (mul_sub_one_pos hk hu.1).ne'
  have h2 := (one_sub_pow_pos hL h0.le hu.2).ne'
  have h3 := (sub_pos.mpr hu.2).ne'
  have d0 := (Real.hasDerivAt_log h0.ne').const_mul (L : ℝ)
  have d1 := ((hasDerivAt_id' u).const_sub 1).log h3
  have d2 := ((hasDerivAt_pow L u).const_sub 1).log h2
  have d3 := (((hasDerivAt_id' u).const_mul (k : ℝ)).sub_const 1).log h1
  refine HasDerivAt.congr_deriv (f := logSpeed k L) (((d0.add d1).add d2).sub d3) ?_
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have e : (k : ℝ) * 1 / (k * u - 1) = (1 + 1 / (k * u - 1)) / u := by
    rw [div_eq_div_iff h1 h0.ne', add_mul, one_div_mul_cancel h1]
    ring
  rw [e]
  unfold turn
  generalize (k : ℝ) * u - 1 = w at h1 ⊢
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

theorem speed_lt_of_turn_pos (hk : 2 ≤ k) (hL : 1 ≤ L) {a b : ℝ} (ha : 1 / (k : ℝ) < a)
    (hab : a < b) (hb : b < 1) (h : ∀ u ∈ Ioo a b, 0 < turn k L u) :
    speed k L b < speed k L a := by
  have hsub : ∀ u ∈ Icc a b, u ∈ Ioo (1 / (k : ℝ)) 1 := fun u hu =>
    ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hm : StrictAntiOn (logSpeed k L) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b) (fun u hu =>
      (hasDerivAt_logSpeed hk hL (hsub u hu)).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu' := hsub u (Ioo_subset_Icc_self hu)
    rw [(hasDerivAt_logSpeed hk hL hu').deriv]
    exact neg_neg_of_pos (div_pos (h u hu) ((inv_models_pos hk).trans hu'.1))
  have h1 := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have h4 : (0 : ℝ) < k - 1 := by linarith [two_le_cast hk]
  have h5 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [speed_eq_exp hk hL (hsub a (left_mem_Icc.mpr hab.le)),
    speed_eq_exp hk hL (hsub b (right_mem_Icc.mpr hab.le))]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h1) (by positivity)

theorem speed_lt_of_turn_neg (hk : 2 ≤ k) (hL : 1 ≤ L) {a b : ℝ} (ha : 1 / (k : ℝ) < a)
    (hab : a < b) (hb : b < 1) (h : ∀ u ∈ Ioo a b, turn k L u < 0) :
    speed k L a < speed k L b := by
  have hsub : ∀ u ∈ Icc a b, u ∈ Ioo (1 / (k : ℝ)) 1 := fun u hu =>
    ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hm : StrictMonoOn (logSpeed k L) (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) (fun u hu =>
      (hasDerivAt_logSpeed hk hL (hsub u hu)).continuousAt.continuousWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu' := hsub u (Ioo_subset_Icc_self hu)
    rw [(hasDerivAt_logSpeed hk hL hu').deriv]
    exact neg_pos.mpr (div_neg_of_neg_of_pos (h u hu) ((inv_models_pos hk).trans hu'.1))
  have h1 := hm (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have h4 : (0 : ℝ) < k - 1 := by linarith [two_le_cast hk]
  have h5 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [speed_eq_exp hk hL (hsub a (left_mem_Icc.mpr hab.le)),
    speed_eq_exp hk hL (hsub b (right_mem_Icc.mpr hab.le))]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h1) (by positivity)

/-! ## The slope near the ends -/

/-- The slope of the cost is unbounded near the rate `0`, so the bitangent does not start at `0`. -/
theorem exists_speed_gt (hk : 2 ≤ k) (hL : 1 ≤ L) {a : ℝ} (ha : 1 / (k : ℝ) < a) (ha1 : a < 1)
    (M : ℝ) : ∃ u ∈ Ioo (1 / (k : ℝ)) a, M < speed k L u := by
  have hK := two_le_cast hk
  have hp := inv_models_pos hk
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h1 := inv_models_lt_one hk
  let q : ℝ → ℝ := fun u => (k * u - 1) / (4 * L * (k - 1) * (u ^ L * (1 - u) * (1 - u ^ L)))
  have hq : ContinuousAt q (1 / (k : ℝ)) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero hL') hk1) (mul_ne_zero
      (mul_ne_zero (pow_pos hp L).ne' (sub_pos.mpr h1).ne') (one_sub_pow_pos hL hp.le h1).ne')
  have hq0 : q (1 / (k : ℝ)) = 0 := by
    have : (k : ℝ) * (1 / k) - 1 = 0 := by rw [mul_one_div_cancel (by linarith)]; ring
    simp only [q, this, zero_div]
  have hM : (0 : ℝ) < 1 / (|M| + 1) := by positivity
  have hev : ∀ᶠ u in 𝓝[>] (1 / (k : ℝ)), q u < 1 / (|M| + 1) :=
    (hq.eventually_lt_const (by rw [hq0]; exact hM)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hum⟩ := (hev.and (Ioo_mem_nhdsGT ha)).exists
  refine ⟨u, hum, ?_⟩
  have hs := speed_pos hk hL ⟨hum.1, hum.2.trans ha1⟩
  have he : q u = 1 / speed k L u := by simp only [q, speed, one_div_div]
  rw [he] at hu
  have := lt_of_one_div_lt_one_div (by positivity) hu
  linarith [le_abs_self M]

/-- The slope of the cost tends to `0` at large rates. -/
theorem exists_speed_lt (hk : 2 ≤ k) {b c : ℝ} (hb : b < 1) (hc : 0 < c) :
    ∃ u ∈ Ioo b 1, speed k L u < c := by
  have hK := two_le_cast hk
  have hq : ContinuousAt (speed k L) 1 := by
    unfold speed
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
  have hq0 : speed k L 1 = 0 := by simp [speed]
  have hev : ∀ᶠ u in 𝓝[<] (1 : ℝ), speed k L u < c :=
    (hq.eventually_lt_const (by rw [hq0]; exact hc)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hu, hum⟩ := (hev.and (Ioo_mem_nhdsLT hb)).exists
  exact ⟨u, hum, hu⟩

/-! ## The two shapes of the cost -/

/-- Below the threshold depth the cost has an increasing derivative. -/
theorem cost_deriv_strictMonoOn (hk : 2 ≤ k) (hL : 2 ≤ L) (h : L < thresholdDepth k) :
    StrictMonoOn (fun r => -speed k L (rateInv k r)) (Ioi 0) := by
  intro r hr s hs hrs
  have hu := inv_models_lt_rateInv hk hr
  have hs1 := (rateInv_mem hk (mem_Ioi.mp hs).le).2
  exact neg_lt_neg (speed_lt_of_turn_pos hk (by omega) hu
    (rateInv_strictMonoOn hk (mem_Ioi.mp hr).le (mem_Ioi.mp hs).le hrs) hs1 fun u hu' =>
      turn_pos hk hL h (hu.trans hu'.1) (hu'.2.trans hs1))

/-- From the threshold depth on, the cost is convex, concave and convex. -/
theorem exists_incDecInc_cost (hk : 2 ≤ k) (hL : 1 ≤ L) (h : thresholdDepth k ≤ L) :
    ∃ α β : ℝ, IncDecInc (cost k L) (fun r => -speed k L (rateInv k r)) α β := by
  obtain ⟨a, b, ha, hab, hb, h1, h2, h3⟩ := exists_turn_signs hk hL h
  have hma : a ∈ Ico (1 / (k : ℝ)) 1 := ⟨ha.le, hab.trans hb⟩
  have hmb : b ∈ Ico (1 / (k : ℝ)) 1 := ⟨(ha.trans hab).le, hb⟩
  have ra := rateInv_rate hk hma
  have rb := rateInv_rate hk hmb
  have hα : 0 < rate k a := by
    rw [← rate_inv_models hk]
    exact rate_strictMonoOn hk (inv_models_mem hk) hma ha
  have hαβ : rate k a < rate k b := rate_strictMonoOn hk hma hmb hab
  have hmono := rateInv_strictMonoOn hk
  have hβ0 := (hα.trans hαβ).le
  refine ⟨rate k a, rate k b, hα, hαβ, continuousOn_cost hk, fun r hr => hasDerivAt_cost hk hL hr,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr s hs hrs
    have hu := inv_models_lt_rateInv hk hr.1
    have hsa : rateInv k s ≤ a := ra ▸ hmono.monotoneOn hs.1.le hα.le hs.2
    exact neg_lt_neg (speed_lt_of_turn_pos hk hL hu (hmono hr.1.le hs.1.le hrs)
      (hsa.trans_lt (hab.trans hb)) fun u hu' => h1 u ⟨hu.trans hu'.1, hu'.2.trans_le hsa⟩)
  · intro r hr s hs hrs
    have hr0 := hα.trans_le hr.1
    have hs0 := hα.trans_le hs.1
    have har : a ≤ rateInv k r := ra ▸ hmono.monotoneOn hα.le hr0.le hr.1
    have hsb : rateInv k s ≤ b := rb ▸ hmono.monotoneOn hs0.le hβ0 hs.2
    exact neg_lt_neg (speed_lt_of_turn_neg hk hL (ha.trans_le har) (hmono hr0.le hs0.le hrs)
      (hsb.trans_lt hb) fun u hu' => h2 u ⟨har.trans_lt hu'.1, hu'.2.trans_le hsb⟩)
  · intro r hr s hs hrs
    have hr0 : 0 ≤ r := hβ0.trans hr
    have hs0 : 0 ≤ s := hβ0.trans hs
    have hbr : b ≤ rateInv k r := rb ▸ hmono.monotoneOn hβ0 hr0 hr
    have hs1 := (rateInv_mem hk hs0).2
    exact neg_lt_neg (speed_lt_of_turn_pos hk hL ((ha.trans hab).trans_le hbr) (hmono hr0 hs0 hrs)
      hs1 fun u hu' => h3 u ⟨hbr.trans_lt hu'.1, hu'.2.trans hs1⟩)
  · intro v
    obtain ⟨u, hu, huv⟩ := exists_speed_gt hk hL ha (hab.trans hb) (-v)
    have hmu : u ∈ Ico (1 / (k : ℝ)) 1 := ⟨hu.1.le, hu.2.trans (hab.trans hb)⟩
    refine ⟨rate k u, ⟨?_, (rate_strictMonoOn hk hmu hma hu.2).le⟩, ?_⟩
    · rw [← rate_inv_models hk]
      exact rate_strictMonoOn hk (inv_models_mem hk) hmu hu.1
    · simp only [rateInv_rate hk hmu]
      linarith
  · obtain ⟨u, hu, huv⟩ := exists_speed_lt (L := L) hk hb (speed_pos hk hL ⟨ha, hab.trans hb⟩)
    have hmu : u ∈ Ico (1 / (k : ℝ)) 1 := ⟨((ha.trans hab).trans hu.1).le, hu.2⟩
    refine ⟨rate k u, rate_strictMonoOn hk hmb hmu hu.1, ?_⟩
    simp only [rateInv_rate hk hmu, ra]
    linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
