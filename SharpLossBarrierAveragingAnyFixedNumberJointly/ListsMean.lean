/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.ListsTrim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The expected loss of weight in the trimming step

Estimate (8) of Section 3 of the written proof, summed over the vertices, and the resulting bound
for the weight that trimming removes.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

theorem integrable_of_lintegral_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal C) : Integrable f μ ∧ ∫ x, f x ∂μ ≤ C := by
  have hi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0)]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- The number `ξ` of Section 3, for the conditional bounds `h` and lists of length `m`. -/
def overlap (k m : ℕ) (h : ℕ → ℝ) : ℝ :=
  ∑ A : Finset (Fin k), if 2 ≤ A.card then h A.card / (m : ℝ) ^ (A.card - 1) else 0

section Counts

variable {k m : ℕ} (hm : 1 ≤ m) {h : ℕ → ℝ} (h0 : ∀ s, 0 ≤ h s)

include h0 in
theorem overlap_nonneg : 0 ≤ overlap k m h :=
  Finset.sum_nonneg fun A _ => by
    split_ifs
    · have := h0 A.card; positivity
    · exact le_rfl

include hm h0

theorem sum_shared_one_le (h1 : h 1 = 1) (i : Fin k) :
    ∑ A : Finset (Fin k), (m : ℝ) ^ (k - A.card) * (if i ∈ A then h A.card else 0) ≤
      (m : ℝ) ^ (k - 1) * (1 + overlap k m h) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : ∀ A : Finset (Fin k), (m : ℝ) ^ (k - A.card) * (if i ∈ A then h A.card else 0) ≤
      (m : ℝ) ^ (k - 1) * ((if A = {i} then 1 else 0) +
        if 2 ≤ A.card then h A.card / (m : ℝ) ^ (A.card - 1) else 0) := by
    intro A
    have hrhs : 0 ≤ (if 2 ≤ A.card then h A.card / (m : ℝ) ^ (A.card - 1) else 0) := by
      split_ifs
      · have := h0 A.card; positivity
      · exact le_rfl
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi]
      have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
      have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨i, hi⟩
      rcases hA1.eq_or_lt with hA | hA
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA.symm
        rw [Finset.mem_singleton] at hi
        subst hi
        simp [h1]
      · have hne : A ≠ {i} := fun h' => by rw [h'] at hA; simp at hA
        rw [ite_eq_right hne, ite_eq_left (show 2 ≤ A.card from hA), zero_add]
        have h3 : (m : ℝ) ^ (k - 1) = (m : ℝ) ^ (k - A.card) * (m : ℝ) ^ (A.card - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h3]
        refine le_of_eq ?_
        field_simp
    · rw [ite_eq_right hi, mul_zero]
      refine mul_nonneg (by positivity) (add_nonneg ?_ hrhs)
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum fun A _ => h2 A).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, overlap]
  simp

theorem sum_shared_two_le {i l : Fin k} (hil : i ≠ l) :
    ∑ A : Finset (Fin k), (m : ℝ) ^ (k - A.card) * (if i ∈ A ∧ l ∈ A then h A.card else 0) ≤
      (m : ℝ) ^ (k - 1) * overlap k m h := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [overlap, Finset.mul_sum]
  refine Finset.sum_le_sum fun A _ => ?_
  by_cases hi : i ∈ A ∧ l ∈ A
  · have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
    have hA2 : 2 ≤ A.card := by
      rw [← Finset.card_pair hil]
      exact Finset.card_le_card (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hi.1
        · rw [Finset.mem_singleton.mp hx]; exact hi.2)
    rw [ite_eq_left hi, ite_eq_left hA2]
    have h3 : (m : ℝ) ^ (k - 1) = (m : ℝ) ^ (k - A.card) * (m : ℝ) ^ (A.card - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h3]
    refine le_of_eq ?_
    field_simp
  · rw [ite_eq_right hi, mul_zero]
    refine mul_nonneg (by positivity) ?_
    split_ifs
    · have := h0 A.card; positivity
    · exact le_rfl

end Counts

section Mean

variable {k m : ℕ} {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- The weight `u_e = W(z_e) / m^(k-1)` of an edge. -/
def edgeWeight (w : (Fin k → E) → ℝ) (y : Fin k → Fin m → E) (e : Fin k → Fin m) : ℝ :=
  w (pick e y) / (m : ℝ) ^ (k - 1)

variable {w : (Fin k → E) → ℝ} (hw : Measurable w)

include hw in
@[fun_prop]
theorem measurable_edgeWeight (e : Fin k → Fin m) :
    Measurable fun y : Fin k → Fin m → E => edgeWeight w y e :=
  (hw.comp (measurable_pick e)).div_const _

include hw in
theorem measurable_trimmed_edgeWeight (δ : ℝ) (e : Fin k → Fin m) :
    Measurable fun y : Fin k → Fin m → E => listTrim δ (edgeWeight w y) e := by
  have h1 := measurable_edgeWeight (m := m) hw
  unfold listTrim
  refine (h1 e).mul (Measurable.mul ?_ ?_)
  · refine Finset.measurable_prod _ fun i _ => ?_
    exact (measurable_const.max (Finset.measurable_sum _ fun f _ => h1 f)).inv
  · refine Finset.measurable_prod _ fun q _ => ?_
    by_cases hq : q.1 = q.2
    · simp only [hq, ne_eq, not_true_eq_false, false_and, ite_false]; exact measurable_const
    · simp only [ne_eq, hq, not_false_eq_true, true_and]
      exact Measurable.ite (measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun f _ => h1 f)) measurable_const measurable_const

variable (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∫⁻ z, ENNReal.ofReal (w z) ∂tupleLaw k ν ≤ 1)

include hw hw0 hw1

omit [IsProbabilityMeasure ν] in
theorem integrable_weight : Integrable w (tupleLaw k ν) :=
  (integrable_of_lintegral_le hw hw0 zero_le_one (by simpa using hw1)).1

omit [MeasurableSpace E] hw hw1 in
theorem edgeWeight_nonneg (y : Fin k → Fin m → E) (e : Fin k → Fin m) : 0 ≤ edgeWeight w y e :=
  div_nonneg (hw0 _) (by positivity)

theorem integrable_edgeWeight (e : Fin k → Fin m) :
    Integrable (fun y => edgeWeight w y e) (listLaw k m ν) := by
  have h1 : MeasurePreserving (pick e) (listLaw k m ν) (tupleLaw k ν) :=
    ⟨measurable_pick e, map_pick ν e⟩
  exact (h1.integrable_comp_of_integrable (integrable_weight ν hw hw0 hw1)).div_const _

omit hw0 hw1 in
theorem integral_edgeWeight (e : Fin k → Fin m) :
    ∫ y, edgeWeight w y e ∂listLaw k m ν = (∫ z, w z ∂tupleLaw k ν) / (m : ℝ) ^ (k - 1) := by
  have h1 : MeasurePreserving (pick e) (listLaw k m ν) (tupleLaw k ν) :=
    ⟨measurable_pick e, map_pick ν e⟩
  simp only [edgeWeight]
  rw [integral_div, ← h1.map_eq, integral_map (measurable_pick e).aemeasurable
    hw.aestronglyMeasurable]

variable {h : ℕ → ℝ} (h0 : ∀ s, 0 ≤ h s) (hh0 : h 0 = 1) (hh1 : h 1 = 1)
  (hcond : ∀ A : Finset (Fin k), A.Nonempty → ∀ φ : ({i // i ∈ A} → E) → ENNReal, Measurable φ →
      ∫⁻ z, φ (fun i => z i) * ENNReal.ofReal (w z) ∂tupleLaw k ν ≤
        ENNReal.ofReal (h A.card) * ∫⁻ u, φ u ∂(Measure.pi fun _ : {i // i ∈ A} => ν))

include h0 hh0 hcond

theorem integral_edgeWeight_mul_le (e f : Fin k → Fin m) :
    Integrable (fun y => edgeWeight w y e * edgeWeight w y f) (listLaw k m ν) ∧
    ∫ y, edgeWeight w y e * edgeWeight w y f ∂listLaw k m ν ≤
      h (agree e f).card / ((m : ℝ) ^ (k - 1)) ^ 2 := by
  have h1 := lintegral_pair_le ν (W := fun z => ENNReal.ofReal (w z)) hw.ennreal_ofReal
    (fun s => ENNReal.ofReal (h s)) hw1 (by simp [hh0]) hcond e f
  have h2 := integrable_of_lintegral_le (μ := listLaw k m ν)
    (f := fun y => w (pick e y) * w (pick f y))
    ((hw.comp (measurable_pick e)).mul (hw.comp (measurable_pick f)))
    (fun y => mul_nonneg (hw0 _) (hw0 _)) (h0 (agree e f).card) (by
      simpa only [ENNReal.ofReal_mul (hw0 _)] using h1)
  have h3 : (fun y : Fin k → Fin m → E => edgeWeight w y e * edgeWeight w y f) =
      fun y => w (pick e y) * w (pick f y) / ((m : ℝ) ^ (k - 1)) ^ 2 := by
    funext y; rw [edgeWeight, edgeWeight, div_mul_div_comm, sq]
  rw [h3]
  refine ⟨h2.1.div_const _, ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right h2.2 (by positivity)

/-- The double sum over edges that both second moments in (8) reduce to. -/
theorem sum_integral_shared_le (g : Finset (Fin k) → Prop) [DecidablePred g] {B : ℝ}
    (hB : ∑ A : Finset (Fin k), (m : ℝ) ^ (k - A.card) * (if g A then h A.card else 0) ≤
      (m : ℝ) ^ (k - 1) * B) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∫ y, ∑ e, ∑ f, (if g (agree e f) then edgeWeight w y e * edgeWeight w y f else 0)
      ∂listLaw k m ν ≤ m * B := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hint : ∀ e f, Integrable (fun y =>
      if g (agree e f) then edgeWeight w y e * edgeWeight w y f else 0) (listLaw k m ν) := by
    intro e f
    split_ifs
    · exact (integral_edgeWeight_mul_le ν hw hw0 hw1 h0 hh0 hcond e f).1
    · exact integrable_zero _ _ _
  rw [integral_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => hint e f]
  have h1 : ∀ e : Fin k → Fin m, ∫ y, ∑ f,
      (if g (agree e f) then edgeWeight w y e * edgeWeight w y f else 0) ∂listLaw k m ν ≤
      (m : ℝ) ^ (k - 1) * B / ((m : ℝ) ^ (k - 1)) ^ 2 := by
    intro e
    rw [integral_finsetSum _ fun f _ => hint e f]
    have h2 : ∀ f, ∫ y, (if g (agree e f) then edgeWeight w y e * edgeWeight w y f else 0)
        ∂listLaw k m ν ≤
        (if g (agree e f) then h (agree e f).card else 0) / ((m : ℝ) ^ (k - 1)) ^ 2 := by
      intro f
      split_ifs
      · exact (integral_edgeWeight_mul_le ν hw hw0 hw1 h0 hh0 hcond e f).2
      · simp
    refine (Finset.sum_le_sum fun f _ => h2 f).trans ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (sum_agree_le e (fun A => if g A then h A.card else 0) fun A => ?_).trans hB
    split_ifs
    · exact h0 _
    · exact le_rfl
  refine (Finset.sum_le_sum fun e _ => h1 e).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  push_cast
  rw [pow_succ]
  field_simp

include hh1

/-- The expected loss of weight in the trimming step of Section 3. The number `s` bounds the root
mean square deviation of the degrees from one. -/
theorem integral_trim_loss_le (hk : 1 ≤ k) (hm : 1 ≤ m) {τ δ s : ℝ}
    (hτ : 1 - τ ≤ ∫ z, w z ∂tupleLaw k ν) (hδ : 0 < δ) (hs : 0 < s)
    (hs2 : overlap k m h + 2 * τ ≤ s ^ 2) :
    ∫ y, ∑ e, (edgeWeight w y e - listTrim δ (edgeWeight w y) e) ∂listLaw k m ν ≤
      k * m * s + k ^ 2 * m * overlap k m h / δ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hξ := overlap_nonneg (k := k) (m := m) h0
  have hu := fun y => edgeWeight_nonneg (m := m) hw0 y
  have hprod := fun e f => (integral_edgeWeight_mul_le (m := m) ν hw hw0 hw1 h0 hh0 hcond e f).1
  have hdeg2 : ∀ (i : Fin k) (y : Fin k → Fin m → E), ∑ x, degree (edgeWeight w y) i x ^ 2 =
      ∑ e, ∑ f, if i ∈ agree e f then edgeWeight w y e * edgeWeight w y f else 0 := by
    intro i y
    have h1 := sum_mul_degree (u := edgeWeight w y) i (degree (edgeWeight w y) i)
    simp only [← sq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [degree, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and, mul_ite, mul_zero, eq_comm]
  have hcod2 : ∀ (i l : Fin k) (y : Fin k → Fin m → E),
      ∑ x, ∑ x', codegree (edgeWeight w y) i l x x' ^ 2 =
      ∑ e, ∑ f, if i ∈ agree e f ∧ l ∈ agree e f then
        edgeWeight w y e * edgeWeight w y f else 0 := by
    intro i l y
    have h1 := sum_mul_codegree (u := edgeWeight w y) i l (codegree (edgeWeight w y) i l)
    simp only [← sq] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [codegree, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and, mul_ite, mul_zero, eq_comm]
  have hidouble : ∀ g : Finset (Fin k) → Prop, [DecidablePred g] → Integrable (fun y =>
      ∑ e : Fin k → Fin m, ∑ f, if g (agree e f) then edgeWeight w y e * edgeWeight w y f else 0)
      (listLaw k m ν) := by
    intro g _
    refine integrable_finsetSum _ fun e _ => integrable_finsetSum _ fun f _ => ?_
    split_ifs
    · exact hprod e f
    · exact integrable_zero _ _ _
  have hideg2 : ∀ i, Integrable (fun y => ∑ x, degree (edgeWeight (m := m) w y) i x ^ 2)
      (listLaw k m ν) := fun i => by
    simp only [hdeg2]; exact hidouble fun A => i ∈ A
  have hicod2 : ∀ i l, Integrable (fun y =>
      ∑ x, ∑ x', codegree (edgeWeight (m := m) w y) i l x x' ^ 2) (listLaw k m ν) := fun i l => by
    simp only [hcod2]; exact hidouble fun A => i ∈ A ∧ l ∈ A
  have hsumdeg : ∀ (i : Fin k) (y : Fin k → Fin m → E),
      ∑ x, degree (edgeWeight w y) i x = ∑ e, edgeWeight w y e := by
    intro i y
    have h1 := sum_mul_degree (u := edgeWeight w y) i fun _ => 1
    simpa using h1.symm
  have hisum : Integrable (fun y => ∑ e : Fin k → Fin m, edgeWeight w y e) (listLaw k m ν) :=
    integrable_finsetSum _ fun e _ => integrable_edgeWeight ν hw hw0 hw1 e
  have hmass : ∫ y, ∑ e : Fin k → Fin m, edgeWeight w y e ∂listLaw k m ν =
      m * ∫ z, w z ∂tupleLaw k ν := by
    rw [integral_finsetSum _ fun e _ => integrable_edgeWeight ν hw hw0 hw1 e]
    simp only [integral_edgeWeight ν hw]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    push_cast
    rw [pow_succ]
    field_simp
  -- the bound at each vertex, summed
  let R : (Fin k → Fin m → E) → ℝ := fun y =>
    (∑ i, ((m * s + (∑ x, degree (edgeWeight w y) i x ^ 2 - 2 * ∑ e, edgeWeight w y e + m) / s) /
      2)) + ∑ q : Fin k × Fin k, if q.1 ≠ q.2 then
        (∑ x, ∑ x', codegree (edgeWeight w y) q.1 q.2 x x' ^ 2) / δ else 0
  have hR : ∀ y, ∑ e, (edgeWeight w y e - listTrim δ (edgeWeight w y) e) ≤ R y := by
    intro y
    refine (sum_sub_trimmed_le (hu y) hδ hs).trans (add_le_add (le_of_eq ?_) le_rfl)
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∑ x, (degree (edgeWeight w y) i x - 1) ^ 2 =
        ∑ x, degree (edgeWeight w y) i x ^ 2 - 2 * ∑ e, edgeWeight w y e + m := by
      rw [← hsumdeg i y, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have : (m : ℝ) = ∑ _x : Fin m, 1 := by simp
      rw [this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [← h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div]
    simp
  have hiA : ∀ i : Fin k, Integrable (fun y =>
      (m * s + (∑ x, degree (edgeWeight (m := m) w y) i x ^ 2 -
      2 * ∑ e, edgeWeight w y e + m) / s) / 2) (listLaw k m ν) := fun i =>
    ((integrable_const _).add ((((hideg2 i).sub (hisum.const_mul 2)).add
      (integrable_const _)).div_const s)).div_const 2
  have hiB : ∀ q : Fin k × Fin k, Integrable (fun y => if q.1 ≠ q.2 then
      (∑ x, ∑ x', codegree (edgeWeight (m := m) w y) q.1 q.2 x x' ^ 2) / δ else 0)
      (listLaw k m ν) := fun q => by
    split_ifs
    · exact (hicod2 _ _).div_const _
    · exact integrable_zero _ _ _
  have hiR : Integrable R (listLaw k m ν) :=
    (integrable_finsetSum _ fun i _ => hiA i).add (integrable_finsetSum _ fun q _ => hiB q)
  have hileft : Integrable (fun y => ∑ e : Fin k → Fin m,
      (edgeWeight w y e - listTrim δ (edgeWeight w y) e)) (listLaw k m ν) := by
    refine integrable_finsetSum _ fun e _ => ?_
    refine (integrable_edgeWeight ν hw hw0 hw1 e).sub ?_
    refine (integrable_edgeWeight ν hw hw0 hw1 e).mono'
      (measurable_trimmed_edgeWeight hw δ e).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (listTrim_nonneg (hu y) e)]
    exact listTrim_le (hu y) e
  refine (integral_mono hileft hiR hR).trans ?_
  rw [integral_add (integrable_finsetSum _ fun i _ => hiA i)
    (integrable_finsetSum _ fun q _ => hiB q), integral_finsetSum _ fun i _ => hiA i,
    integral_finsetSum _ fun q _ => hiB q]
  refine add_le_add ?_ ?_
  · have h1 : ∀ i : Fin k, ∫ y, (m * s + (∑ x, degree (edgeWeight (m := m) w y) i x ^ 2 -
        2 * ∑ e, edgeWeight w y e + m) / s) / 2 ∂listLaw k m ν ≤ m * s := by
      intro i
      have h2 : ∫ y, ∑ x, degree (edgeWeight (m := m) w y) i x ^ 2 ∂listLaw k m ν ≤
          m * (1 + overlap k m h) := by
        simp only [hdeg2]
        exact sum_integral_shared_le ν hw hw0 hw1 h0 hh0 hcond (fun A => i ∈ A)
          (sum_shared_one_le hm h0 hh1 i) hk hm
      have hI1 : Integrable (fun y => ∑ x, degree (edgeWeight (m := m) w y) i x ^ 2 -
          2 * ∑ e, edgeWeight w y e) (listLaw k m ν) := (hideg2 i).sub (hisum.const_mul 2)
      have hI2 : Integrable (fun y => (∑ x, degree (edgeWeight (m := m) w y) i x ^ 2 -
          2 * ∑ e, edgeWeight w y e + m) / s) (listLaw k m ν) :=
        (hI1.add (integrable_const _)).div_const s
      have hI3 : ∫ y, 2 * ∑ e : Fin k → Fin m, edgeWeight w y e ∂listLaw k m ν =
          2 * (m * ∫ z, w z ∂tupleLaw k ν) := by rw [integral_const_mul, hmass]
      rw [integral_div, integral_add (integrable_const _) hI2, integral_div,
        integral_add hI1 (integrable_const _), integral_sub (hideg2 i) (hisum.const_mul 2), hI3]
      simp only [integral_const, probReal_univ, one_smul]
      have h3 : (∫ y, ∑ x, degree (edgeWeight (m := m) w y) i x ^ 2 ∂listLaw k m ν) -
          2 * (m * ∫ z, w z ∂tupleLaw k ν) + m ≤ m * s ^ 2 := by
        have h4 := mul_le_mul_of_nonneg_left hτ hm0.le
        have h5 := mul_le_mul_of_nonneg_left hs2 hm0.le
        nlinarith
      have h6 := div_le_div_of_nonneg_right h3 hs.le
      have h7 : m * s ^ 2 / s = m * s := by field_simp
      linarith
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    simp; ring
  · have h1 : ∀ q : Fin k × Fin k, ∫ y, (if q.1 ≠ q.2 then
        (∑ x, ∑ x', codegree (edgeWeight (m := m) w y) q.1 q.2 x x' ^ 2) / δ else 0)
        ∂listLaw k m ν ≤ m * overlap k m h / δ := by
      intro q
      split_ifs with hq
      · rw [integral_div]
        refine div_le_div_of_nonneg_right ?_ hδ.le
        simp only [hcod2]
        exact sum_integral_shared_le ν hw hw0 hw1 h0 hh0 hcond (fun A => q.1 ∈ A ∧ q.2 ∈ A)
          (sum_shared_two_le hm h0 hq) hk hm
      · rw [integral_zero]; positivity
    refine (Finset.sum_le_sum fun q _ => h1 q).trans (le_of_eq ?_)
    simp [Fintype.card_prod]; ring

end Mean

end SharpLossBarrierAveragingAnyFixedNumberJointly
