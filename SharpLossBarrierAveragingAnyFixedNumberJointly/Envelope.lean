/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.CostShape
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The limiting cost

The function `C_(k,L)` is `h_(k,L)` below the threshold depth. From the threshold depth on, it
follows the bitangent chord between two points and is `h_(k,L)` elsewhere. Upper bounds come from
mixtures of at most two rates, and lower bounds come from supporting lines. The file also has the
consequences that the other sections of the written proof use: attainment by two rates,
monotonicity in the rate and in the number of models, and the comparison with an average over `d`
coordinates.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Set

variable {k L : ℕ}

/-- Every admissible mixture of rates bounds `C_(k,L)` from above. -/
theorem envelope_le (hk : 2 ≤ k) {m : ℕ} (hm : 1 ≤ m) (θ r : Fin m → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, θ i = 1) {x : ℝ} (hx : ∑ i, θ i * r i ≤ x) :
    envelope k L x ≤ ∑ i, θ i * cost k L (r i) := by
  refine csInf_le ⟨0, ?_⟩ ⟨m, θ, r, hm, hθ, hr, hsum, hx, rfl⟩
  rintro _ ⟨m, θ, r, -, hθ, hr, -, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (cost_mem_Icc hk (hr i)).1

theorem envelope_le_two (hk : 2 ≤ k) {a b θ x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hx : (1 - θ) * a + θ * b ≤ x) :
    envelope k L x ≤ (1 - θ) * cost k L a + θ * cost k L b := by
  have h := envelope_le (L := L) hk (m := 2) (by omega) ![1 - θ, θ] ![a, b]
    (by simp [Fin.forall_fin_two, hθ, hθ1]) (by simp [Fin.forall_fin_two, ha, hb])
    (by simp [Fin.sum_univ_two]) (x := x) (by simpa [Fin.sum_univ_two] using hx)
  simpa [Fin.sum_univ_two] using h

theorem envelope_le_cost (hk : 2 ≤ k) {x : ℝ} (hx : 0 ≤ x) : envelope k L x ≤ cost k L x := by
  have h := envelope_le_two (L := L) hk hx hx le_rfl zero_le_one (x := x) (by simp)
  simpa using h

/-- The infimum in `C_(k,L)(x)` is over a nonempty set, so lower bounds pass to it. -/
theorem le_envelope {x c : ℝ} (hx : 0 ≤ x)
    (h : ∀ (m : ℕ) (θ r : Fin m → ℝ), (∀ i, 0 ≤ θ i) → (∀ i, 0 ≤ r i) → ∑ i, θ i = 1 →
      ∑ i, θ i * r i ≤ x → c ≤ ∑ i, θ i * cost k L (r i)) : c ≤ envelope k L x := by
  refine le_csInf ⟨_, 1, fun _ => 1, fun _ => x, le_rfl, fun _ => zero_le_one, fun _ => hx,
    by simp, by simp, rfl⟩ ?_
  rintro _ ⟨m, θ, r, -, hθ, hr, hsum, hle, rfl⟩
  exact h m θ r hθ hr hsum hle

/-- A decreasing line below the cost is below `C_(k,L)`. This is the lower bound for the envelope in
every case of Section 7. -/
theorem le_envelope_of_line {x c v : ℝ} (hx : 0 ≤ x) (hv : v ≤ 0)
    (h : ∀ r, 0 ≤ r → c + v * (r - x) ≤ cost k L r) : c ≤ envelope k L x := by
  refine le_envelope hx fun m θ r hθ hr hsum hle => ?_
  have h1 : ∑ i, θ i * (c + v * (r i - x)) ≤ ∑ i, θ i * cost k L (r i) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (hr i)) (hθ i)
  have h2 : ∑ i, θ i * (c + v * (r i - x)) = (c - v * x) * ∑ i, θ i + v * ∑ i, θ i * r i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, hsum] at h1
  have h3 := mul_le_mul_of_nonpos_left hle hv
  linarith

theorem envelope_eq_cost_of_line (hk : 2 ≤ k) {x v : ℝ} (hx : 0 ≤ x) (hv : v ≤ 0)
    (h : ∀ r, 0 ≤ r → cost k L x + v * (r - x) ≤ cost k L r) : envelope k L x = cost k L x :=
  le_antisymm (envelope_le_cost hk hx) (le_envelope_of_line hx hv h)

/-- At the rate `0` there is no supporting line, since the cost has slope `-∞` there. All rates of a
mixture with positive weight are `0`. -/
theorem envelope_zero_eq (hk : 2 ≤ k) : envelope k L 0 = cost k L 0 := by
  refine le_antisymm (envelope_le_cost hk le_rfl)
    (le_envelope le_rfl fun m θ r hθ hr hsum hle => ?_)
  have h0 : ∀ i ∈ Finset.univ, 0 ≤ θ i * r i := fun i _ => mul_nonneg (hθ i) (hr i)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).mp (le_antisymm hle (Finset.sum_nonneg h0))
  have h2 : ∑ i, θ i * cost k L (r i) = ∑ i, θ i * cost k L 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases mul_eq_zero.mp (h1 i hi) with h | h <;> rw [h]
    simp
  rw [h2, ← Finset.sum_mul, hsum, one_mul]

theorem neg_speed_nonpos (hk : 2 ≤ k) (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x) :
    -speed k L (rateInv k x) ≤ 0 :=
  neg_nonpos.mpr (speed_pos hk hL ⟨inv_models_lt_rateInv hk hx, (rateInv_mem hk hx.le).2⟩).le

/-- **When unequal allocations help.** Let `k, L ≥ 2`.

1. If `L < L_*(k)`, then `C_(k,L) = h_(k,L)` on `[0, ∞)`.
2. If `L ≥ L_*(k)`, there is exactly one pair of numbers `0 < s < t` at which the graph of
   `h_(k,L)` has a common tangent, which means that the derivatives of `h_(k,L)` at `s` and at `t`
   are both equal to the slope of the chord between `s` and `t`. On the open interval `(s, t)` the
   function `C_(k,L)` is this chord, and it is strictly below `h_(k,L)`. At all other points of
   `[0, ∞)` it equals `h_(k,L)`. -/
theorem envelope_shape (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) :
    (L < thresholdDepth k → ∀ x : ℝ, 0 ≤ x → envelope k L x = cost k L x) ∧
    (thresholdDepth k ≤ L → ∃ s t : ℝ, 0 < s ∧ s < t ∧
      HasDerivAt (cost k L) ((cost k L t - cost k L s) / (t - s)) s ∧
      HasDerivAt (cost k L) ((cost k L t - cost k L s) / (t - s)) t ∧
      (∀ s' t' : ℝ, 0 < s' → s' < t' →
        HasDerivAt (cost k L) ((cost k L t' - cost k L s') / (t' - s')) s' →
        HasDerivAt (cost k L) ((cost k L t' - cost k L s') / (t' - s')) t' → s' = s ∧ t' = t) ∧
      (∀ x ∈ Set.Ioo s t,
        envelope k L x = cost k L s + (cost k L t - cost k L s) / (t - s) * (x - s) ∧
        envelope k L x < cost k L x) ∧
      ∀ x : ℝ, 0 ≤ x → x ∉ Set.Ioo s t → envelope k L x = cost k L x) := by
  have hL1 : 1 ≤ L := by omega
  constructor
  · intro h x hx
    rcases hx.eq_or_lt with rfl | hx0
    · exact envelope_zero_eq hk
    · exact envelope_eq_cost_of_line hk hx (neg_speed_nonpos hk hL1 hx0) fun r hr =>
        tangent_le_of_strictMonoOn (continuousOn_cost hk) (fun r hr => hasDerivAt_cost hk hL1 hr)
          (cost_deriv_strictMonoOn hk hL h) hx0 hr
  · intro h
    obtain ⟨α, β, H⟩ := exists_incDecInc_cost hk hL1 h
    obtain ⟨s, t, v, hs, hst, h1, h2, h3⟩ := H.exists_bitangent
    have slope : ∀ {s t v : ℝ}, s < t → cost k L t = cost k L s + v * (t - s) →
        (cost k L t - cost k L s) / (t - s) = v := by
      intro s t v hst h3
      rw [h3, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.mpr hst).ne']
    have hv := slope hst h3
    have hv0 : v ≤ 0 := h1 ▸ neg_speed_nonpos hk hL1 hs
    refine ⟨s, t, hs, hst, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv]
      exact h1 ▸ H.deriv s hs
    · rw [hv]
      exact h2 ▸ H.deriv t (hs.trans hst)
    · intro s' t' hs' hst' d1 d2
      have hne : t' - s' ≠ 0 := (sub_pos.mpr hst').ne'
      exact H.bitangent_unique hs hst h1 h2 h3 hs' hst' ((H.deriv s' hs').unique d1)
        ((H.deriv t' (hs'.trans hst')).unique d2) (by field_simp; ring)
    · intro x hx
      have hx0 := hs.trans hx.1
      have hlt := H.bitangent_lt hs hst h1 h2 h3 hx0.le hx.1.ne' hx.2.ne
      have he : envelope k L x = cost k L s + v * (x - s) := by
        refine le_antisymm ?_ (le_envelope_of_line hx0.le hv0 fun r hr => ?_)
        · have hts := sub_pos.mpr hst
          have h4 := envelope_le_two (L := L) hk hs.le (hs.trans hst).le
            (div_nonneg (sub_pos.mpr hx.1).le hts.le)
            ((div_le_one hts).mpr (by linarith [hx.2])) (x := x)
            (le_of_eq (by field_simp; ring))
          refine h4.trans (le_of_eq ?_)
          rw [h3]
          field_simp
          ring
        · have := H.bitangent_le hs hst h1 h2 h3 hr
          linarith
      rw [hv, he]
      exact ⟨rfl, hlt⟩
    · intro x hx hxs
      rcases hx.eq_or_lt with rfl | hx0
      · exact envelope_zero_eq hk
      · exact envelope_eq_cost_of_line hk hx (neg_speed_nonpos hk hL1 hx0) fun r hr =>
          H.tangent_le hs hst h1 h2 h3 hx0 hxs hr

/-! ## Attainment and its consequences -/

/-- The limiting cost is attained by a mixture of two rates. Section 7 turns this mixture into a
choice of diagonal entries. -/
theorem exists_two_rates (hk : 2 ≤ k) (hL : 2 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    ∃ a b θ : ℝ, 0 ≤ a ∧ a ≤ b ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ (1 - θ) * a + θ * b = x ∧
      envelope k L x = (1 - θ) * cost k L a + θ * cost k L b := by
  have one : envelope k L x = cost k L x → ∃ a b θ : ℝ, 0 ≤ a ∧ a ≤ b ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
      (1 - θ) * a + θ * b = x ∧ envelope k L x = (1 - θ) * cost k L a + θ * cost k L b :=
    fun h => ⟨x, x, 0, hx, le_rfl, le_rfl, zero_le_one, by ring, by rw [h]; ring⟩
  obtain ⟨h1, h2⟩ := envelope_shape k L hk hL
  rcases lt_or_ge L (thresholdDepth k) with h | h
  · exact one (h1 h x hx)
  · obtain ⟨s, t, hs, hst, -, -, -, h3, h4⟩ := h2 h
    by_cases hxs : x ∈ Ioo s t
    · have hts := sub_pos.mpr hst
      refine ⟨s, t, (x - s) / (t - s), hs.le, hst.le, div_nonneg (sub_pos.mpr hxs.1).le hts.le,
        (div_le_one hts).mpr (by linarith [hxs.2]), by field_simp; ring, ?_⟩
      rw [(h3 x hxs).1]
      field_simp
      ring
    · exact one (h4 x hx hxs)

theorem two_mix_lt {p q p' q' θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hp : p < p') (hq : q < q') :
    (1 - θ) * p + θ * q < (1 - θ) * p' + θ * q' := by
  rcases hθ.eq_or_lt with rfl | h
  · simpa using hp
  · have h1 := mul_lt_mul_of_pos_left hq h
    have h2 := mul_le_mul_of_nonneg_left hp.le (sub_nonneg.mpr hθ1)
    linarith

/-- The limiting cost decreases strictly in the rate: raise both rates of an optimal mixture. -/
theorem envelope_strictAntiOn (hk : 2 ≤ k) (hL : 2 ≤ L) :
    StrictAntiOn (envelope k L) (Ici 0) := by
  intro x hx y hy hxy
  obtain ⟨a, b, θ, ha, hab, hθ, hθ1, hmix, he⟩ := exists_two_rates hk hL hx
  have hb := ha.trans hab
  have hanti := cost_strictAntiOn (L := L) hk (by omega)
  have ha' : 0 ≤ a + (y - x) := by linarith
  have hb' : 0 ≤ b + (y - x) := by linarith
  rw [he]
  refine (envelope_le_two hk ha' hb' hθ hθ1 (by linarith)).trans_lt (two_mix_lt hθ hθ1 ?_ ?_)
  · exact hanti ha ha' (by linarith)
  · exact hanti hb hb' (by linarith)

/-- The strict increase of `C_(k,L)(x)` in `k` at the end of Section 7. -/
theorem envelope_strictMonoOn_models (hL : 2 ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    StrictMonoOn (fun m : ℕ => envelope m L x) (Ici 2) := by
  intro m hm n hn hmn
  obtain ⟨a, b, θ, ha, hab, hθ, hθ1, hmix, he⟩ := exists_two_rates (mem_Ici.mp hn) hL hx
  have hb := ha.trans hab
  simp only
  rw [he]
  exact (envelope_le_two hm ha hb hθ hθ1 hmix.le).trans_lt (two_mix_lt hθ hθ1
    (cost_lt_of_lt (by omega) hm hmn ha) (cost_lt_of_lt (by omega) hm hmn hb))

/-- An average of the cost over coordinates is a mixture with equal weights. -/
theorem envelope_le_mean (hk : 2 ≤ k) {d : ℕ} (hd : 1 ≤ d) (r : Fin d → ℝ) (hr : ∀ i, 0 ≤ r i)
    (x : ℝ) (hx : (∑ i, r i) / d ≤ x) : envelope k L x ≤ (∑ i, cost k L (r i)) / d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h := envelope_le (L := L) hk hd (fun _ => 1 / (d : ℝ)) r (fun _ => by positivity) hr
    (by simp [hd0]) (x := x) (by rwa [← Finset.mul_sum, one_div_mul_eq_div])
  rw [← Finset.mul_sum, one_div_mul_eq_div] at h
  exact h

theorem sum_two_values {n d : ℕ} (hn : n ≤ d) (p q : ℝ) :
    ∑ i : Fin d, (if (i : ℕ) < n then p else q) = n * p + (d - n) * q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Fin.sum_univ_add]
  simp

/-- The bound `V_d ≤ C_(k,L) + 1/d` of Section 7: give `⌊θ d⌋` coordinates the larger of two optimal
rates and the other coordinates the smaller one. -/
theorem exists_rates (hk : 2 ≤ k) (hL : 2 ≤ L) {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ∃ r : Fin d → ℝ, (∀ i, 0 ≤ r i) ∧ ∑ i, r i ≤ d * x ∧
      (∑ i, cost k L (r i)) / d ≤ envelope k L x + 1 / d := by
  obtain ⟨a, b, θ, ha, hab, hθ, hθ1, hmix, he⟩ := exists_two_rates hk hL hx
  have hb := ha.trans hab
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hθd : 0 ≤ θ * d := by positivity
  have hn1 := Nat.floor_le hθd
  have hn2 := Nat.lt_floor_add_one (θ * d)
  have hnd : ⌊θ * d⌋₊ ≤ d := Nat.floor_le_of_le (by nlinarith)
  set n := ⌊θ * d⌋₊
  have hca := cost_mem_Icc (L := L) hk ha
  have hcb := cost_mem_Icc (L := L) hk hb
  have hcab : cost k L b ≤ cost k L a :=
    (cost_strictAntiOn (L := L) hk (by omega)).antitoneOn ha hb hab
  refine ⟨fun i => if (i : ℕ) < n then b else a, fun i => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hb, ha]
  · rw [sum_two_values hnd, ← hmix]
    have := mul_le_mul_of_nonneg_right hn1 (sub_nonneg.mpr hab)
    linarith
  · simp only [apply_ite (cost k L)]
    rw [sum_two_values hnd, he, div_le_iff₀ hd0, add_mul, one_div_mul_cancel hd0.ne']
    have h1 := mul_le_mul_of_nonneg_right hn2.le (sub_nonneg.mpr hcab)
    have h2 : cost k L a - cost k L b ≤ 1 := by linarith [hca.2, hcb.1]
    linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
