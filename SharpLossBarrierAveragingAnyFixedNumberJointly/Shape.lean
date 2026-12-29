/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functions whose derivative increases, decreases and increases

The written proof takes the lower convex envelope of the cost from its shape: a convex piece, a
concave piece and a convex piece. This file does that step for a general function on `[0, ∞)`.
There is one line that touches the graph from below at two points, it is the only bitangent line,
and tangents at positive arguments outside the open contact interval support the graph from below.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Set

/-- The shape of the cost from the threshold depth on. The derivative `h'` increases on `(0, α]`,
decreases on `[α, β]` and increases on `[β, ∞)`. It is unbounded below near `0`, and it comes back
above its value at `α`. -/
structure IncDecInc (h h' : ℝ → ℝ) (α β : ℝ) : Prop where
  pos : 0 < α
  lt : α < β
  cont : ContinuousOn h (Ici 0)
  deriv : ∀ r, 0 < r → HasDerivAt h (h' r) r
  inc_left : StrictMonoOn h' (Ioc 0 α)
  dec_mid : StrictAntiOn h' (Icc α β)
  inc_right : StrictMonoOn h' (Ici β)
  unbounded : ∀ v, ∃ r ∈ Ioc 0 α, h' r < v
  back : ∃ r, β < r ∧ h' α < h' r

section Slopes

variable {h h' : ℝ → ℝ}

/-- The mean value theorem in the form used for all comparisons with a line. -/
theorem exists_slope (hc : ContinuousOn h (Ici 0)) (hd : ∀ r, 0 < r → HasDerivAt h (h' r) r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : ∃ c ∈ Ioo a b, h b = h a + h' c * (b - a) := by
  obtain ⟨c, hcm, hce⟩ := exists_hasDerivAt_eq_slope h h' hab
    (hc.mono fun x hx => ha.trans hx.1) fun x hx => hd x (ha.trans_lt hx.1)
  refine ⟨c, hcm, ?_⟩
  have : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [hce]
  field_simp
  ring

theorem lt_of_slope_gt (hc : ContinuousOn h (Ici 0)) (hd : ∀ r, 0 < r → HasDerivAt h (h' r) r)
    {a b v : ℝ} (ha : 0 ≤ a) (hab : a < b) (hv : ∀ r ∈ Ioo a b, v < h' r) :
    h a + v * (b - a) < h b := by
  obtain ⟨c, hcm, hce⟩ := exists_slope hc hd ha hab
  have := mul_lt_mul_of_pos_right (hv c hcm) (sub_pos.mpr hab)
  linarith

theorem lt_of_slope_lt (hc : ContinuousOn h (Ici 0)) (hd : ∀ r, 0 < r → HasDerivAt h (h' r) r)
    {a b v : ℝ} (ha : 0 ≤ a) (hab : a < b) (hv : ∀ r ∈ Ioo a b, h' r < v) :
    h b < h a + v * (b - a) := by
  obtain ⟨c, hcm, hce⟩ := exists_slope hc hd ha hab
  have := mul_lt_mul_of_pos_right (hv c hcm) (sub_pos.mpr hab)
  linarith

/-- Tangent lines support a function with increasing derivative. This is the case below the
threshold depth. -/
theorem tangent_le_of_strictMonoOn (hc : ContinuousOn h (Ici 0))
    (hd : ∀ r, 0 < r → HasDerivAt h (h' r) r) (hm : StrictMonoOn h' (Ioi 0)) {x r : ℝ}
    (hx : 0 < x) (hr : 0 ≤ r) : h x + h' x * (r - x) ≤ h r := by
  rcases lt_trichotomy r x with h1 | rfl | h1
  · have := lt_of_slope_lt hc hd hr h1 (v := h' x) fun y hy =>
      hm (hr.trans_lt hy.1) hx hy.2
    linarith
  · simp
  · exact (lt_of_slope_gt hc hd hx.le h1 fun y hy => hm hx (hx.trans hy.1) hy.1).le

/-- The derivative at the right end of an interval where the function is smallest at that end. -/
theorem deriv_nonpos_of_min_right {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b) (hf : HasDerivAt f f' b)
    (hmin : ∀ x ∈ Icc a b, f b ≤ f x) : f' ≤ 0 := by
  have hl : IsLocalMinOn f (Icc a b) b := (isMinOn_iff.mpr hmin).isLocalMinOn
  have h1 := hl.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt (y := a - b)
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1
  by_contra hcon
  have := mul_pos (sub_pos.mpr hab) (not_le.mp hcon)
  linarith

theorem deriv_nonneg_of_min_left {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b) (hf : HasDerivAt f f' a)
    (hmin : ∀ x ∈ Icc a b, f a ≤ f x) : 0 ≤ f' := by
  have hl : IsLocalMinOn f (Icc a b) a := (isMinOn_iff.mpr hmin).isLocalMinOn
  have h1 := hl.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt (y := b - a)
    (sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h1
  exact nonneg_of_mul_nonneg_right h1 (sub_pos.mpr hab)

end Slopes

namespace IncDecInc

variable {h h' : ℝ → ℝ} {α β : ℝ}

/-- Existence of the bitangent. The smallest values of `h r - v r` over the left piece and over a
bounded part of the right piece are continuous in `v`, and they change order between the two extreme
slopes. -/
theorem exists_bitangent (H : IncDecInc h h' α β) :
    ∃ s t v : ℝ, 0 < s ∧ s < t ∧ h' s = v ∧ h' t = v ∧ h t = h s + v * (t - s) := by
  obtain ⟨R, hβR, hR⟩ := H.back
  have hα := H.pos
  have hαβ := H.lt
  have hβ : 0 < β := hα.trans hαβ
  have hslope : h' β < h' α := H.dec_mid (left_mem_Icc.mpr hαβ.le) (right_mem_Icc.mpr hαβ.le) hαβ
  -- a continuous extension of `h`
  have hcont : Continuous fun r => h (max 0 r) :=
    H.cont.comp_continuous (continuous_const.max continuous_id) fun r => le_max_left 0 r
  let f : ℝ → ℝ → ℝ := fun v r => h (max 0 r) - v * r
  have hf : Continuous (Function.uncurry f) :=
    (hcont.comp continuous_snd).sub (continuous_fst.mul continuous_snd)
  have hfv : ∀ v, Continuous (f v) := fun v => hcont.sub (continuous_const.mul continuous_id)
  have hfe : ∀ v r, 0 ≤ r → f v r = h r - v * r := fun v r hr => by
    simp only [f, max_eq_right hr]
  have c1 : Continuous fun v => sInf (f v '' Icc 0 α) := isCompact_Icc.continuous_sInf hf
  have c2 : Continuous fun v => sInf (f v '' Icc β R) := isCompact_Icc.continuous_sInf hf
  have min1 : ∀ v, ∃ ℓ ∈ Icc 0 α, sInf (f v '' Icc 0 α) = f v ℓ ∧ ∀ r ∈ Icc 0 α, f v ℓ ≤ f v r :=
    fun v => isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr hα.le)
      (hfv v).continuousOn
  have min2 : ∀ v, ∃ ℓ ∈ Icc β R, sInf (f v '' Icc β R) = f v ℓ ∧ ∀ r ∈ Icc β R, f v ℓ ≤ f v r :=
    fun v => isCompact_Icc.exists_sInf_image_eq_and_le (nonempty_Icc.mpr hβR.le)
      (hfv v).continuousOn
  -- the order of the two smallest values at the two extreme slopes
  have e1 : sInf (f (h' β) '' Icc 0 α) - sInf (f (h' β) '' Icc β R) < 0 := by
    obtain ⟨ℓ, hℓ, h1, h2⟩ := min1 (h' β)
    obtain ⟨z, hz, h3, -⟩ := min2 (h' β)
    have h4 := h2 α (right_mem_Icc.mpr hα.le)
    rw [h1, h3]
    rw [hfe _ α hα.le] at h4
    rw [hfe _ z (hβ.le.trans hz.1)]
    have h5 := lt_of_slope_gt H.cont H.deriv hα.le hαβ (v := h' β) fun r hr =>
      H.dec_mid ⟨hr.1.le, hr.2.le⟩ (right_mem_Icc.mpr hαβ.le) hr.2
    have h6 : h β + h' β * (z - β) ≤ h z := by
      rcases hz.1.eq_or_lt with h7 | h7
      · rw [← h7]; simp
      · exact (lt_of_slope_gt H.cont H.deriv hβ.le h7 fun r hr =>
          H.inc_right self_mem_Ici hr.1.le hr.1).le
    linarith
  have e2 : 0 < sInf (f (h' α) '' Icc 0 α) - sInf (f (h' α) '' Icc β R) := by
    obtain ⟨ℓ, hℓ, h1, -⟩ := min1 (h' α)
    obtain ⟨z, hz, h3, h2⟩ := min2 (h' α)
    have h4 := h2 β (left_mem_Icc.mpr hβR.le)
    rw [h1, h3]
    rw [hfe _ β hβ.le] at h4
    rw [hfe _ ℓ hℓ.1]
    have h5 := lt_of_slope_lt H.cont H.deriv hα.le hαβ (v := h' α) fun r hr =>
      H.dec_mid (left_mem_Icc.mpr hαβ.le) ⟨hr.1.le, hr.2.le⟩ hr.1
    have h6 : h α ≤ h ℓ + h' α * (α - ℓ) := by
      rcases hℓ.2.eq_or_lt with h7 | h7
      · rw [h7]; simp
      · exact (lt_of_slope_lt H.cont H.deriv hℓ.1 h7 fun r hr =>
          H.inc_left ⟨hℓ.1.trans_lt hr.1, hr.2.le⟩ ⟨hα, le_rfl⟩ hr.2).le
    linarith
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Ioo hslope.le (c1.sub c2).continuousOn ⟨e1, e2⟩
  obtain ⟨ℓ, hℓ, h1, hℓm⟩ := min1 v
  obtain ⟨z, hz, h2, hzm⟩ := min2 v
  have hval : f v ℓ = f v z := by
    have : sInf (f v '' Icc 0 α) - sInf (f v '' Icc β R) = 0 := hv0
    linarith
  have hdf : ∀ r, 0 < r → HasDerivAt (f v) (h' r - v) r := by
    intro r hr
    have h3 := (H.deriv r hr).sub ((hasDerivAt_id r).const_mul v)
    rw [mul_one] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with x hx using hfe v x hx.le
  -- the two smallest values are at interior points
  have hℓ0 : 0 < ℓ := by
    refine hℓ.1.lt_of_ne fun h0 => ?_
    obtain ⟨r, hr, hrv⟩ := H.unbounded v
    have h3 := hℓm r ⟨hr.1.le, hr.2⟩
    rw [← h0, hfe _ _ le_rfl, hfe _ _ hr.1.le] at h3
    have h4 := lt_of_slope_lt H.cont H.deriv le_rfl hr.1 (v := v) fun y hy =>
      (H.inc_left ⟨hy.1, hy.2.le.trans hr.2⟩ hr hy.2).trans hrv
    linarith
  have hℓα : ℓ < α := by
    refine hℓ.2.lt_of_ne fun h0 => ?_
    have := deriv_nonpos_of_min_right hα (hdf α hα) (h0 ▸ hℓm)
    linarith [hv.2]
  have hzβ : β < z := by
    refine hz.1.lt_of_ne fun h0 => ?_
    have := deriv_nonneg_of_min_left hβR (hdf β hβ) (h0 ▸ hzm)
    linarith [hv.1]
  have hzR : z < R := by
    refine hz.2.lt_of_ne fun h0 => ?_
    have := deriv_nonpos_of_min_right hβR (hdf R (hβ.trans hβR)) (h0 ▸ hzm)
    linarith [hv.2]
  have hz0 : 0 < z := hβ.trans hzβ
  have m1 : IsLocalMin (f v) ℓ := (isMinOn_iff.mpr hℓm).isLocalMin (Icc_mem_nhds hℓ0 hℓα)
  have m2 : IsLocalMin (f v) z := (isMinOn_iff.mpr hzm).isLocalMin (Icc_mem_nhds hzβ hzR)
  have d1 : h' ℓ - v = 0 := m1.hasDerivAt_eq_zero (hdf ℓ hℓ0)
  have d2 : h' z - v = 0 := m2.hasDerivAt_eq_zero (hdf z hz0)
  rw [hfe _ _ hℓ0.le, hfe _ _ hz0.le] at hval
  exact ⟨ℓ, z, v, hℓ0, hℓα.trans (hαβ.trans hzβ), by linarith, by linarith, by linarith⟩

/-- The two points of a bitangent line are in the two outer pieces, and the derivative crosses the
slope of the line once in between. -/
theorem bitangent_pieces (H : IncDecInc h h' α β) {s t v : ℝ} (hs : 0 < s) (hst : s < t)
    (h1 : h' s = v) (h2 : h' t = v) (h3 : h t = h s + v * (t - s)) :
    s < α ∧ β < t ∧ ∃ c ∈ Ioo α β, h' c = v := by
  obtain ⟨c, hc, hce⟩ := exists_slope H.cont H.deriv hs.le hst
  have hcv : h' c = v := by
    have h4 : h' c * (t - s) = v * (t - s) := by linarith
    exact mul_right_cancel₀ (sub_pos.mpr hst).ne' h4
  have hsα : s < α := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases le_total c β with hcβ | hcβ
    · have := H.dec_mid ⟨hcon, hc.1.le.trans hcβ⟩ ⟨hcon.trans hc.1.le, hcβ⟩ hc.1
      linarith
    · have := H.inc_right hcβ (hcβ.trans hc.2.le) hc.2
      linarith
  have htβ : β < t := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases le_total c α with hcα | hcα
    · have := H.inc_left ⟨hs, hc.1.le.trans hcα⟩ ⟨hs.trans hc.1, hcα⟩ hc.1
      linarith
    · have := H.dec_mid ⟨hcα, hc.2.le.trans hcon⟩ ⟨hcα.trans hc.2.le, hcon⟩ hc.2
      linarith
  refine ⟨hsα, htβ, c, ⟨?_, ?_⟩, hcv⟩
  · by_contra hcon
    have := H.inc_left ⟨hs, hsα.le⟩ ⟨hs.trans hc.1, not_lt.mp hcon⟩ hc.1
    linarith
  · by_contra hcon
    have := H.inc_right (not_lt.mp hcon) htβ.le hc.2
    linarith

/-- A bitangent line is strictly below the graph away from its two points. -/
theorem bitangent_lt (H : IncDecInc h h' α β) {s t v : ℝ} (hs : 0 < s) (hst : s < t)
    (h1 : h' s = v) (h2 : h' t = v) (h3 : h t = h s + v * (t - s)) {r : ℝ} (hr : 0 ≤ r)
    (hrs : r ≠ s) (hrt : r ≠ t) : h s + v * (r - s) < h r := by
  obtain ⟨hsα, htβ, c, hc, hcv⟩ := H.bitangent_pieces hs hst h1 h2 h3
  have hα := H.pos
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · have := lt_of_slope_lt H.cont H.deriv hr hlt (v := v) fun y hy => h1 ▸
      H.inc_left ⟨hr.trans_lt hy.1, hy.2.le.trans hsα.le⟩ ⟨hs, hsα.le⟩ hy.2
    linarith
  rcases le_total r c with hrc | hrc
  · refine lt_of_slope_gt H.cont H.deriv hs.le hgt fun y hy => ?_
    rcases le_total y α with hyα | hyα
    · exact h1 ▸ H.inc_left ⟨hs, hsα.le⟩ ⟨hs.trans hy.1, hyα⟩ hy.1
    · have hyc := hy.2.trans_le hrc
      exact hcv ▸ H.dec_mid ⟨hyα, hyc.le.trans hc.2.le⟩ ⟨hc.1.le, hc.2.le⟩ hyc
  rcases lt_or_gt_of_ne hrt with hlt | hgt
  · have := lt_of_slope_lt H.cont H.deriv hr hlt (v := v) fun y hy => by
      have hcy := hrc.trans_lt hy.1
      rcases le_total y β with hyβ | hyβ
      · exact hcv ▸ H.dec_mid ⟨hc.1.le, hc.2.le⟩ ⟨hc.1.le.trans hcy.le, hyβ⟩ hcy
      · exact h2 ▸ H.inc_right hyβ htβ.le hy.2
    linarith
  · have := lt_of_slope_gt H.cont H.deriv (hs.trans hst).le hgt (v := v) fun y hy => h2 ▸
      H.inc_right htβ.le (htβ.le.trans hy.1.le) hy.1
    linarith

theorem bitangent_le (H : IncDecInc h h' α β) {s t v : ℝ} (hs : 0 < s) (hst : s < t)
    (h1 : h' s = v) (h2 : h' t = v) (h3 : h t = h s + v * (t - s)) {r : ℝ} (hr : 0 ≤ r) :
    h s + v * (r - s) ≤ h r := by
  by_cases hrs : r = s
  · subst hrs; simp
  by_cases hrt : r = t
  · subst hrt; exact h3.ge
  exact (H.bitangent_lt hs hst h1 h2 h3 hr hrs hrt).le

/-- Two supporting lines with different slopes touch the graph in the order of their slopes. This
excludes a second bitangent of a larger slope. -/
theorem not_bitangent_of_lt (H : IncDecInc h h' α β) {s t v s' t' v' : ℝ} (hs : 0 < s)
    (hst : s < t) (h1 : h' s = v) (h2 : h' t = v) (h3 : h t = h s + v * (t - s)) (hs' : 0 < s')
    (hst' : s' < t') (h1' : h' s' = v') (h2' : h' t' = v') (h3' : h t' = h s' + v' * (t' - s')) :
    ¬ v < v' := by
  intro hv
  have a1 := H.bitangent_le hs hst h1 h2 h3 hs'.le
  have a2 := H.bitangent_le hs' hst' h1' h2' h3' (hs.trans hst).le
  have a3 := (H.bitangent_pieces hs hst h1 h2 h3).2.1
  have a4 := (H.bitangent_pieces hs' hst' h1' h2' h3').1
  have a5 : s' < t := a4.trans (H.lt.trans a3)
  have a6 := mul_pos (sub_pos.mpr hv) (sub_pos.mpr a5)
  linarith

/-- Uniqueness of the bitangent. -/
theorem bitangent_unique (H : IncDecInc h h' α β) {s t v s' t' v' : ℝ} (hs : 0 < s)
    (hst : s < t) (h1 : h' s = v) (h2 : h' t = v) (h3 : h t = h s + v * (t - s)) (hs' : 0 < s')
    (hst' : s' < t') (h1' : h' s' = v') (h2' : h' t' = v') (h3' : h t' = h s' + v' * (t' - s')) :
    s' = s ∧ t' = t := by
  have hv : v = v' := le_antisymm
    (not_lt.mp (H.not_bitangent_of_lt hs' hst' h1' h2' h3' hs hst h1 h2 h3))
    (not_lt.mp (H.not_bitangent_of_lt hs hst h1 h2 h3 hs' hst' h1' h2' h3'))
  subst hv
  have a0 := H.bitangent_le hs' hst' h1' h2' h3' hs.le
  have a1 : s' = s ∨ s' = t := by
    by_contra hcon
    rw [not_or] at hcon
    have := H.bitangent_lt hs hst h1 h2 h3 hs'.le hcon.1 hcon.2
    linarith
  have a2 : t' = s ∨ t' = t := by
    by_contra hcon
    rw [not_or] at hcon
    have := H.bitangent_lt hs hst h1 h2 h3 (hs'.trans hst').le hcon.1 hcon.2
    linarith
  rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl
  · exact absurd hst' (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (hst.trans hst') (lt_irrefl _)
  · exact absurd hst' (lt_irrefl _)

/-- At positive `x` outside `(s,t)`, the tangent supports the graph from below. -/
theorem tangent_le (H : IncDecInc h h' α β) {s t v : ℝ} (hs : 0 < s) (hst : s < t)
    (h1 : h' s = v) (h2 : h' t = v) (h3 : h t = h s + v * (t - s)) {x r : ℝ} (hx : 0 < x)
    (hxs : x ∉ Ioo s t) (hr : 0 ≤ r) : h x + h' x * (r - x) ≤ h r := by
  obtain ⟨hsα, htβ, -⟩ := H.bitangent_pieces hs hst h1 h2 h3
  have hbi := H.bitangent_le hs hst h1 h2 h3 hr
  rcases le_or_gt x s with hxs' | hxs'
  · -- `x` on the left convex piece
    have local_le : ∀ y, 0 ≤ y → y ≤ s → h x + h' x * (y - x) ≤ h y := by
      intro y hy hys
      rcases lt_trichotomy y x with h4 | rfl | h4
      · have := lt_of_slope_lt H.cont H.deriv hy h4 (v := h' x) fun w hw =>
          H.inc_left ⟨hy.trans_lt hw.1, (hw.2.le.trans hxs').trans hsα.le⟩
            ⟨hx, hxs'.trans hsα.le⟩ hw.2
        linarith
      · simp
      · exact (lt_of_slope_gt H.cont H.deriv hx.le h4 fun w hw =>
          H.inc_left ⟨hx, hxs'.trans hsα.le⟩ ⟨hx.trans hw.1, (hw.2.le.trans hys).trans hsα.le⟩
            hw.1).le
    rcases le_or_gt r s with hrs | hrs
    · exact local_le r hr hrs
    · have a1 := local_le s hs.le le_rfl
      have a2 : h' x ≤ v := h1 ▸ H.inc_left.monotoneOn ⟨hx, hxs'.trans hsα.le⟩ ⟨hs, hsα.le⟩ hxs'
      have a3 := mul_nonneg (sub_nonneg.mpr a2) (sub_pos.mpr hrs).le
      linarith
  · -- `x` on the right convex piece
    have hxt : t ≤ x := not_lt.mp fun h4 => hxs ⟨hxs', h4⟩
    have ht0 := hs.trans hst
    have local_le : ∀ y, t ≤ y → h x + h' x * (y - x) ≤ h y := by
      intro y hy
      rcases lt_trichotomy y x with h4 | rfl | h4
      · have := lt_of_slope_lt H.cont H.deriv (ht0.le.trans hy) h4 (v := h' x) fun w hw =>
          H.inc_right (htβ.le.trans (hy.trans hw.1.le)) (htβ.le.trans hxt) hw.2
        linarith
      · simp
      · exact (lt_of_slope_gt H.cont H.deriv hx.le h4 fun w hw =>
          H.inc_right (htβ.le.trans hxt) (htβ.le.trans (hxt.trans hw.1.le)) hw.1).le
    rcases le_or_gt t r with hrt | hrt
    · exact local_le r hrt
    · have a1 := local_le t le_rfl
      have a2 : v ≤ h' x := h2 ▸ H.inc_right.monotoneOn htβ.le (htβ.le.trans hxt) hxt
      have a3 := mul_nonneg (sub_nonneg.mpr a2) (sub_pos.mpr hrt).le
      linarith

end IncDecInc

end SharpLossBarrierAveragingAnyFixedNumberJointly
