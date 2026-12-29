/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rate and its inverse

Monotonicity, range and convexity of the rate `J_k`, its growth in the number `k` of models, and the
first properties of the cost `h_(k,L)`. These are the facts about `J_k` in Sections 6 and 7 of the
written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Set

section Basic

variable {k : ℕ}

theorem two_le_cast (hk : 2 ≤ k) : (2 : ℝ) ≤ k := by exact_mod_cast hk

theorem inv_models_pos (hk : 2 ≤ k) : (0 : ℝ) < 1 / k := by
  have := two_le_cast hk
  positivity

theorem inv_models_lt_one (hk : 2 ≤ k) : 1 / (k : ℝ) < 1 := by
  have := two_le_cast hk
  rw [div_lt_one (by linarith)]
  linarith

theorem one_le_mul_of_inv_le (hk : 2 ≤ k) {u : ℝ} (hu : 1 / (k : ℝ) ≤ u) : 1 ≤ k * u := by
  have := two_le_cast hk
  rwa [div_le_iff₀' (by linarith)] at hu

/-- The derivative `J_k'` at the start of Section 7. -/
theorem hasDerivAt_rate (hk : 2 ≤ k) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    HasDerivAt (rate k) ((k * u - 1) / (2 * (k - 1) * u * (1 - u))) u := by
  have hK := two_le_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hu1 : 1 - u ≠ 0 := by linarith
  have d1 : HasDerivAt (fun x : ℝ => Real.log (k * x)) (k / (k * u)) u := by
    have h := ((hasDerivAt_id u).const_mul (k : ℝ)).log (mul_ne_zero hk0 h0.ne')
    simpa using h
  have d2 : HasDerivAt (fun x : ℝ => Real.log (k * (1 - x) / (k - 1)))
      ((k * (-1) / (k - 1)) / (k * (1 - u) / (k - 1))) u := by
    have h := ((((hasDerivAt_id u).const_sub 1).const_mul (k : ℝ)).div_const ((k : ℝ) - 1)).log
      (div_ne_zero (mul_ne_zero hk0 hu1) hk1)
    simpa using h
  have h := ((d1.add (d2.const_mul ((k : ℝ) - 1))).neg).div_const (2 * ((k : ℝ) - 1))
  refine h.congr_deriv ?_
  field_simp
  ring

theorem continuousOn_rate (hk : 2 ≤ k) : ContinuousOn (rate k) (Ico (1 / (k : ℝ)) 1) :=
  fun _ hu => (hasDerivAt_rate hk ((inv_models_pos hk).trans_le hu.1)
    hu.2).continuousAt.continuousWithinAt

theorem rate_strictMonoOn (hk : 2 ≤ k) : StrictMonoOn (rate k) (Ico (1 / (k : ℝ)) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (continuousOn_rate hk) ?_
  intro u hu
  rw [interior_Ico] at hu
  have hK := two_le_cast hk
  have h0 : 0 < u := (inv_models_pos hk).trans hu.1
  rw [(hasDerivAt_rate hk h0 hu.2).deriv]
  have h1 : 0 < k * u - 1 := by
    have := hu.1
    rw [div_lt_iff₀' (by linarith)] at this
    linarith
  have h2 : 0 < 1 - u := by linarith [hu.2]
  have h3 : (0 : ℝ) < k - 1 := by linarith
  positivity

theorem rate_inv_models (hk : 2 ≤ k) : rate k (1 / k) = 0 := by
  have hK := two_le_cast hk
  have h1 : (k : ℝ) ≠ 0 := by linarith
  have h2 : (k : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (k : ℝ) * (1 - 1 / k) / (k - 1) = 1 := by field_simp
  rw [rate, h3, mul_one_div_cancel h1]
  simp

theorem inv_models_mem (hk : 2 ≤ k) : 1 / (k : ℝ) ∈ Ico (1 / (k : ℝ)) 1 :=
  ⟨le_rfl, inv_models_lt_one hk⟩

theorem rate_nonneg (hk : 2 ≤ k) {u : ℝ} (hu : u ∈ Ico (1 / (k : ℝ)) 1) : 0 ≤ rate k u := by
  rw [← rate_inv_models hk]
  exact (rate_strictMonoOn hk).monotoneOn (inv_models_mem hk) hu hu.1

/-- An explicit point near `1` with a large rate. It gives surjectivity in `rate_bijective`. -/
theorem exists_le_rate (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) :
    ∃ u ∈ Ico (1 / (k : ℝ)) 1, r ≤ rate k u := by
  have hK := two_le_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hE : 0 < Real.exp (-2 * r) := Real.exp_pos _
  have hE1 : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  set ε : ℝ := (k - 1) / k * (Real.exp (-2 * r) / k) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ (k - 1) / k := by
    have : Real.exp (-2 * r) / k ≤ 1 := by
      rw [div_le_one hk0]; linarith
    exact mul_le_of_le_one_right (by positivity) this
  have hε2 : (k - 1 : ℝ) / k = 1 - 1 / k := by field_simp
  refine ⟨1 - ε, ⟨by linarith, by linarith⟩, ?_⟩
  have hlow : 1 / (k : ℝ) ≤ 1 - ε := by linarith
  have h1 : Real.log (k * (1 - ε)) ≤ Real.log k :=
    Real.log_le_log (by linarith [one_le_mul_of_inv_le hk hlow]) (by nlinarith)
  have h2 : (k : ℝ) * (1 - (1 - ε)) / (k - 1) = Real.exp (-2 * r) / k := by
    rw [hε]; field_simp; ring
  rw [rate, h2, Real.log_div hE.ne' hk0.ne', Real.log_exp, le_div_iff₀ (by linarith)]
  nlinarith

/-- For `k ≥ 2` the rate `J_k` is strictly increasing on `[1/k, 1)` and maps this interval
bijectively onto `[0, ∞)`. -/
theorem rate_bijective (k : ℕ) (hk : 2 ≤ k) :
    StrictMonoOn (rate k) (Set.Ico (1 / (k : ℝ)) 1) ∧
    Set.BijOn (rate k) (Set.Ico (1 / (k : ℝ)) 1) (Set.Ici 0) := by
  refine ⟨rate_strictMonoOn hk, fun u hu => rate_nonneg hk hu, (rate_strictMonoOn hk).injOn, ?_⟩
  intro r hr
  obtain ⟨v, hv, hrv⟩ := exists_le_rate hk hr
  have hsub : Icc (1 / (k : ℝ)) v ⊆ Ico (1 / (k : ℝ)) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hv.2⟩
  have h := intermediate_value_Icc hv.1 ((continuousOn_rate hk).mono hsub)
  obtain ⟨u, hu, hur⟩ := h ⟨by rw [rate_inv_models hk]; exact hr, hrv⟩
  exact ⟨u, hsub hu, hur⟩

theorem rateInv_mem (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) : rateInv k r ∈ Ico (1 / (k : ℝ)) 1 :=
  Function.invFunOn_mem ((rate_bijective k hk).2.surjOn hr)

theorem rate_rateInv (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) : rate k (rateInv k r) = r :=
  Function.invFunOn_eq ((rate_bijective k hk).2.surjOn hr)

theorem rateInv_rate (hk : 2 ≤ k) {u : ℝ} (hu : u ∈ Ico (1 / (k : ℝ)) 1) :
    rateInv k (rate k u) = u :=
  (rate_strictMonoOn hk).injOn (rateInv_mem hk (rate_nonneg hk hu)) hu
    (rate_rateInv hk (rate_nonneg hk hu))

theorem rateInv_strictMonoOn (hk : 2 ≤ k) : StrictMonoOn (rateInv k) (Ici 0) := by
  intro r hr s hs hrs
  rw [← (rate_strictMonoOn hk).lt_iff_lt (rateInv_mem hk hr) (rateInv_mem hk hs),
    rate_rateInv hk hr, rate_rateInv hk hs]
  exact hrs

theorem rateInv_zero_eq (hk : 2 ≤ k) : rateInv k 0 = 1 / k := by
  rw [← rate_inv_models hk, rateInv_rate hk (inv_models_mem hk)]

end Basic

/-! ## Convexity -/

section Convexity

variable {k : ℕ}

theorem rate_convexOn (hk : 2 ≤ k) : ConvexOn ℝ (Ico (1 / (k : ℝ)) 1) (rate k) := by
  have hK := two_le_cast hk
  have hpos := inv_models_pos hk
  refine MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (continuousOn_rate hk) ?_ ?_
  · intro u hu
    rw [interior_Ico] at hu
    exact (hasDerivAt_rate hk (hpos.trans hu.1) hu.2).differentiableAt.differentiableWithinAt
  · intro u hu v hv huv
    rw [interior_Ico] at hu hv
    have hu0 := hpos.trans hu.1
    have hv0 := hpos.trans hv.1
    have hu1 : 0 < 1 - u := by linarith [hu.2]
    have hv1 : 0 < 1 - v := by linarith [hv.2]
    have hk1 : (0 : ℝ) < k - 1 := by linarith
    rw [(hasDerivAt_rate hk hu0 hu.2).deriv, (hasDerivAt_rate hk hv0 hv.2).deriv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ (v - u) * ((1 - u) * (1 - v) + (k - 1) * (u * v)) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith [mul_nonneg hk1.le h]

/-- The extension of the rate by `0` to small arguments. It is used for quadratic forms that may be
below `1/k` in the lower bound of Section 6. -/
theorem rateMax_mono (hk : 2 ≤ k) :
    MonotoneOn (fun u => rate k (max (1 / (k : ℝ)) u)) (Iio 1) := by
  intro u hu v hv huv
  have h1 := inv_models_lt_one hk
  exact (rate_strictMonoOn hk).monotoneOn ⟨le_max_left _ _, max_lt h1 hu⟩
    ⟨le_max_left _ _, max_lt h1 hv⟩ (max_le_max le_rfl huv)

theorem rateMax_convex (hk : 2 ≤ k) :
    ConvexOn ℝ (Iio 1) (fun u => rate k (max (1 / (k : ℝ)) u)) := by
  have h1 := inv_models_lt_one hk
  have hmem : ∀ u ∈ Iio (1 : ℝ), max (1 / (k : ℝ)) u ∈ Ico (1 / (k : ℝ)) 1 :=
    fun u hu => ⟨le_max_left _ _, max_lt h1 hu⟩
  refine ⟨convex_Iio 1, fun u hu v hv s t hs ht hst => ?_⟩
  have hc := (rate_convexOn hk).2 (hmem u hu) (hmem v hv) hs ht hst
  refine le_trans ?_ hc
  have hmem2 := (rate_convexOn hk).1 (hmem u hu) (hmem v hv) hs ht hst
  refine (rate_strictMonoOn hk).monotoneOn
    (hmem _ ((convex_Iio (1 : ℝ)) hu hv hs ht hst)) hmem2 (max_le hmem2.1 ?_)
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)

/-- Convexity of the function `ψ` of Section 6 above its constant part. -/
theorem rate_exp_convex (hk : 2 ≤ k) :
    ConvexOn ℝ (Ico (Real.log (1 / (k : ℝ))) 0) (fun x => rate k (Real.exp x)) := by
  have hK := two_le_cast hk
  have hpos := inv_models_pos hk
  have hmem : ∀ x ∈ Ico (Real.log (1 / (k : ℝ))) 0, Real.exp x ∈ Ico (1 / (k : ℝ)) 1 := by
    intro x hx
    exact ⟨(Real.log_le_iff_le_exp hpos).mp hx.1, Real.exp_lt_one_iff.mpr hx.2⟩
  have hd : ∀ x ∈ Ioo (Real.log (1 / (k : ℝ))) 0, HasDerivAt (fun x => rate k (Real.exp x))
      ((k * Real.exp x - 1) / (2 * (k - 1) * (1 - Real.exp x))) x := by
    intro x hx
    have hm := hmem x ⟨hx.1.le, hx.2⟩
    have h := (hasDerivAt_rate hk (Real.exp_pos x) hm.2).comp x (Real.hasDerivAt_exp x)
    refine h.congr_deriv ?_
    have h1 : 1 - Real.exp x ≠ 0 := by linarith [hm.2]
    have h2 : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  refine MonotoneOn.convexOn_of_deriv (convex_Ico _ _)
    ((continuousOn_rate hk).comp Real.continuous_exp.continuousOn hmem) ?_ ?_
  · intro x hx
    rw [interior_Ico] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ico] at hx hy
    have hx1 := (hmem x ⟨hx.1.le, hx.2⟩).2
    have hy1 := (hmem y ⟨hy.1.le, hy.2⟩).2
    have he := Real.exp_le_exp.mpr hxy
    have hk1 : (0 : ℝ) < k - 1 := by linarith
    have hx2 : 0 < 1 - Real.exp x := by linarith
    have hy2 : 0 < 1 - Real.exp y := by linarith
    rw [(hd x hx).deriv, (hd y hy).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ (Real.exp y - Real.exp x) * (k - 1) * (k - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hk1.le) hk1.le
    nlinarith

end Convexity

/-! ## Growth in the number of models -/

/-- The part of the growth in `k` that does not depend on `u`, with `y = 1/k`. -/
theorem log_growth_pos {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    (1 + y) * Real.log (1 + y) < -Real.log (1 - y) := by
  have hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt
      (fun x => -Real.log (1 - x) - (1 + x) * Real.log (1 + x))
      (1 / (1 - x) - Real.log (1 + x) - 1) x := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hx2 : 1 + x ≠ 0 := by linarith [hx.1]
    have a := ((hasDerivAt_id x).const_sub 1).log hx1
    have b := ((hasDerivAt_id x).const_add 1)
    have c := b.mul (b.log hx2)
    refine (a.neg.sub c).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hmono : StrictMonoOn (fun x => -Real.log (1 - x) - (1 + x) * Real.log (1 + x))
      (Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hd x ⟨hx.1.le, hx.2⟩).deriv]
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith [hx.1])
    have h3 : 0 < 1 - x := by linarith [hx.2]
    have h4 : 1 / (1 - x) = 1 + x + x ^ 2 / (1 - x) := by field_simp; ring
    have h5 : 0 < x ^ 2 / (1 - x) := div_pos (pow_pos hx.1 2) h3
    linarith
  have h := hmono ⟨le_rfl, zero_lt_one⟩ ⟨h0.le, h1⟩ h0
  simp only [sub_zero, Real.log_one, add_zero, mul_zero, neg_zero] at h
  linarith

theorem rate_eq_split {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    2 * rate k u = -Real.log (k * u) / (k - 1) - Real.log k - Real.log (1 - u) +
      Real.log (k - 1) := by
  have hK := two_le_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hu1 : 1 - u ≠ 0 := by linarith
  rw [rate, Real.log_div (mul_ne_zero hk0 hu1) hk1, Real.log_mul hk0 hu1]
  field_simp
  ring

/-- The strict increase of `J_k(u)` in `k` at the end of Section 7. -/
theorem rate_strictMono_models {k : ℕ} (hk : 2 ≤ k) {u : ℝ} (h1 : 1 / (k : ℝ) ≤ u) (h2 : u < 1) :
    rate k u < rate (k + 1) u := by
  have hK := two_le_cast hk
  have h0 : 0 < u := (inv_models_pos hk).trans_le h1
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have e1 := rate_eq_split hk h0 h2
  have e2 := rate_eq_split (show 2 ≤ k + 1 by omega) h0 h2
  push_cast at e2
  have hx : 0 ≤ Real.log (k * u) := Real.log_nonneg (one_le_mul_of_inv_le hk h1)
  have hy0 : (0 : ℝ) < 1 / k := by positivity
  have hg := log_growth_pos hy0 (inv_models_lt_one hk)
  have a1 : Real.log (1 + 1 / (k : ℝ)) = Real.log (k + 1) - Real.log k := by
    rw [← Real.log_div (by linarith) hk0.ne']
    congr 1
    field_simp
  have a2 : Real.log (1 - 1 / (k : ℝ)) = Real.log (k - 1) - Real.log k := by
    rw [← Real.log_div hk1.ne' hk0.ne']
    congr 1
    field_simp
  have a3 : Real.log (((k : ℝ) + 1) * u) = Real.log (k * u) + (Real.log (k + 1) - Real.log k) := by
    rw [Real.log_mul (by linarith) h0.ne', Real.log_mul hk0.ne' h0.ne']
    ring
  rw [a1, a2] at hg
  rw [a3, add_sub_cancel_right] at e2
  have h3 : Real.log (k * u) / k ≤ Real.log (k * u) / (k - 1) :=
    div_le_div_of_nonneg_left hx hk1 (by linarith)
  have e3 : -(Real.log (k * u) + (Real.log (k + 1) - Real.log k)) / (k : ℝ) =
      -(Real.log (k * u) / k) - (Real.log (k + 1) - Real.log k) / k := by ring
  have e4 : (1 + 1 / (k : ℝ)) * (Real.log (k + 1) - Real.log k) =
      (Real.log (k + 1) - Real.log k) + (Real.log (k + 1) - Real.log k) / k := by ring
  have e5 : -Real.log (k * u) / ((k : ℝ) - 1) = -(Real.log (k * u) / (k - 1)) := by ring
  rw [e3] at e2
  rw [e5] at e1
  rw [e4] at hg
  linarith

/-! ## The cost -/

section Cost

variable {k L : ℕ}

theorem pow_rateInv_mem (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) : rateInv k r ^ L ∈ Icc (0 : ℝ) 1 := by
  have h := rateInv_mem hk hr
  have h0 := (inv_models_pos hk).le.trans h.1
  exact ⟨pow_nonneg h0 L, pow_le_one₀ h0 h.2.le⟩

theorem cost_mem_Icc (hk : 2 ≤ k) {r : ℝ} (hr : 0 ≤ r) : cost k L r ∈ Icc (0 : ℝ) 1 := by
  have h := pow_rateInv_mem (L := L) hk hr
  exact ⟨sq_nonneg _, pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])⟩

theorem cost_strictAntiOn (hk : 2 ≤ k) (hL : 1 ≤ L) : StrictAntiOn (cost k L) (Ici 0) := by
  intro r hr s hs hrs
  have h0 := (inv_models_pos hk).le.trans (rateInv_mem hk hr).1
  have h1 := pow_lt_pow_left₀ (rateInv_strictMonoOn hk hr hs hrs) h0 (by omega : L ≠ 0)
  have h2 := (pow_rateInv_mem (L := L) hk hs).2
  exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

/-- The cost is positive, since no finite rate gives perfect agreement. -/
theorem cost_pos (hk : 2 ≤ k) (hL : 1 ≤ L) {r : ℝ} (hr : 0 ≤ r) : 0 < cost k L r := by
  have h := cost_strictAntiOn hk hL hr (show (0 : ℝ) ≤ r + 1 by linarith) (by linarith : r < r + 1)
  exact (cost_mem_Icc (L := L) hk (show (0 : ℝ) ≤ r + 1 by linarith)).1.trans_lt h

/-- More models have a higher cost at every rate, as at the end of Section 7. -/
theorem cost_lt_succ (hk : 2 ≤ k) (hL : 1 ≤ L) {r : ℝ} (hr : 0 ≤ r) :
    cost k L r < cost (k + 1) L r := by
  have hk' : 2 ≤ k + 1 := by omega
  have hm := rateInv_mem hk hr
  have hm' := rateInv_mem hk' hr
  have h0' := (inv_models_pos hk').le.trans hm'.1
  have hle : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
    have := two_le_cast hk
    exact one_div_le_one_div_of_le (by linarith) (by push_cast; linarith)
  have hlt : rateInv (k + 1) r < rateInv k r := by
    rw [← (rate_strictMonoOn hk').lt_iff_lt hm' ⟨hle.trans hm.1, hm.2⟩, rate_rateInv hk' hr]
    calc r = rate k (rateInv k r) := (rate_rateInv hk hr).symm
      _ < _ := rate_strictMono_models hk hm.1 hm.2
  have h1 := pow_lt_pow_left₀ hlt h0' (by omega : L ≠ 0)
  have h2 := (pow_rateInv_mem (L := L) hk hr).2
  exact pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero

theorem cost_lt_of_lt (hL : 1 ≤ L) {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) {r : ℝ} (hr : 0 ≤ r) :
    cost m L r < cost n L r := by
  induction n, hmn using Nat.le_induction with
  | base => exact cost_lt_succ hm hL hr
  | succ n hn ih => exact ih.trans (cost_lt_succ (by omega) hL hr)

end Cost

end SharpLossBarrierAveragingAnyFixedNumberJointly
