/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.NibbleRound
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Excess degree, trimming and acceptance in one round

When codegrees are small, a new degree has a small mean squared deviation from its conditional mean,
given whether the vertex survives (no active edge contains it). The expected excess of the new
degree over one is then small in proportion to the old degree. Scaling every edge down by its excess
degrees restores a fractional matching and costs no more than the total excess. An active edge
with no active competitor is accepted, and this happens with nearly its full activation probability.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The union bound over a family of edge sets of small weight. -/
lemma sum_le_card_mul_of_cover {α β : Type*} [DecidableEq α] {w : α → ℝ} (h0 : ∀ a, 0 ≤ w a)
    {G : Finset α} (T : Finset β) (F : β → Finset α) {δ : ℝ}
    (hG : ∀ g ∈ G, ∃ t ∈ T, g ∈ F t) (hF : ∀ t ∈ T, ∑ a ∈ F t, w a ≤ δ) :
    ∑ a ∈ G, w a ≤ T.card * δ := by
  calc ∑ a ∈ G, w a ≤ ∑ a ∈ G, ∑ t ∈ T, if a ∈ F t then w a else 0 := by
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨t, ht, hgt⟩ := hG g hg
        have := Finset.single_le_sum (s := T) (f := fun t => if g ∈ F t then w g else 0)
          (fun t _ => by split_ifs <;> simp [h0]) ht
        simpa [hgt] using this
    _ = ∑ t ∈ T, ∑ a ∈ G, if a ∈ F t then w a else 0 := Finset.sum_comm
    _ ≤ ∑ t ∈ T, δ := by
        refine Finset.sum_le_sum fun t ht => le_trans ?_ (hF t ht)
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => (Finset.mem_filter.1 ha).2) fun a _ _ => h0 a
    _ = T.card * δ := by simp

/-- The codegree condition: the total weight through two vertices in different classes is at
most `δ`. -/
def CodegreeLe (w : (Fin k → ι) → ℝ) (δ : ℝ) : Prop :=
  ∀ i l x y, i ≠ l → ∑ e with e i = x ∧ e l = y, w e ≤ δ

/-- The new weights scaled down at each of their vertices by the excess degree there. Doing this
at all vertices at once avoids an order on the vertices. -/
def trimmed (w : (Fin k → ι) → ℝ) (η : ℝ) (A : Finset (Fin k → ι)) (e : Fin k → ι) : ℝ :=
  nextWeight w η A e * ∏ i, (max 1 (nextDegree w η A i (e i)))⁻¹

/-- The constant in the bound `second_moment` for the mean squared deviation of a new degree. -/
def momentConst (k : ℕ) : ℝ := 2 ^ k * ((k : ℝ) ^ 2 + k)

/-- The constant has to be nonnegative to combine bounds. -/
lemma momentConst_nonneg (k : ℕ) : 0 ≤ momentConst k := by
  unfold momentConst
  positivity

/-- Converts a squared deviation from `m * z` into a bound for the excess over one, with an error
proportional to the old degree `D`, so that errors add up to a multiple of the total weight. -/
lemma excess_le {X m z s D : ℝ} (hm : m * z ≤ D) (hD0 : 0 ≤ D) (hD : D ≤ 1) (hs : 0 < s)
    (hs1 : s ≤ 1) : max (X - 1) 0 ≤ (X - m * z) ^ 2 / (2 * s) + s * D := by
  refine max_le ?_ (by positivity)
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  set t := X - m * z with ht
  have h1 : X - 1 ≤ t - (1 - D) := by linarith
  have h2 : (X - 1 - s * D) * (2 * s) ≤ (t - (1 - D) - s * D) * (2 * s) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine h2.trans ?_
  have h3 : 0 ≤ s * (2 * (1 - D) + 2 * s * D - s) := by
    refine mul_nonneg hs.le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hD) (sub_nonneg.2 hs1), mul_nonneg hD0 hs.le]
  nlinarith [sq_nonneg (t - s)]

namespace RoundInput

variable {w : (Fin k → ι) → ℝ} {η δ : ℝ}

/-- Bounds the probability that some active edge touches both `e` and `f` and misses the vertex `x`
of class `i`, which is the factor in `pair_moment`. The codegree condition makes it small only when
`e` and `f` have no common vertex outside class `i`. Otherwise the extra `1` makes the bound
trivial, and `second_moment` uses that the total weight of such `f` is small. -/
lemma one_sub_quiet_le (h : RoundInput w η) (hδ : 0 ≤ δ) (hc : CodegreeLe w δ) {i : Fin k}
    {x : ι} {e f : Fin k → ι} (hf : f i = x) :
    1 - quiet w η ((touch e ∩ touch f) \ star i x) ≤
      (k : ℝ) ^ 2 * δ + if ∃ j, j ≠ i ∧ f j = e j then 1 else 0 := by
  split_ifs with hs
  · have h1 := h.quiet_pos ((touch e ∩ touch f) \ star i x)
    have : 0 ≤ (k : ℝ) ^ 2 * δ := by positivity
    linarith
  · have hs' : ∀ j, j ≠ i → f j ≠ e j := fun j hj hfe => hs ⟨j, hj, hfe⟩
    have h1 := h.le_quiet ((touch e ∩ touch f) \ star i x)
    have h2 : ∑ a ∈ (touch e ∩ touch f) \ star i x, w a ≤
        ((Finset.univ : Finset (Fin k × Fin k)).filter fun q => q.1 ≠ q.2).card * δ := by
      refine sum_le_card_mul_of_cover h.nonneg _
        (fun q => Finset.univ.filter fun g => g q.1 = e q.1 ∧ g q.2 = f q.2) ?_ ?_
      · intro g hg
        obtain ⟨hg1, hg2⟩ := Finset.mem_sdiff.1 hg
        obtain ⟨ha, hb⟩ := Finset.mem_inter.1 hg1
        obtain ⟨j, hj⟩ := mem_touch.1 ha
        obtain ⟨l, hl⟩ := mem_touch.1 hb
        rw [mem_star] at hg2
        refine ⟨(j, l), ?_, by simp [hj, hl]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro rfl
        have hji : j ≠ i := by
          rintro rfl
          exact hg2 (hl.trans hf)
        exact hs' j hji (hl.symm.trans hj)
      · rintro ⟨j, l⟩ hq
        exact hc j l (e j) (f l) (Finset.mem_filter.1 hq).2
    have h3 : (((Finset.univ : Finset (Fin k × Fin k)).filter fun q => q.1 ≠ q.2).card : ℝ) ≤
        (k : ℝ) ^ 2 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) fun q => q.1 ≠ q.2
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at this
      exact_mod_cast this
    have h4 : 0 ≤ ∑ a ∈ (touch e ∩ touch f) \ star i x, w a :=
      Finset.sum_nonneg fun a _ => h.nonneg a
    have h5 := mul_le_mul_of_nonneg_right h3 hδ
    nlinarith [h.rate_le, h.rate_pos]

/-- The mean squared deviation of a new degree from its conditional mean, given whether the vertex
survives, for the concentration step. -/
lemma second_moment (h : RoundInput w η) (hδ : 0 ≤ δ) (hc : CodegreeLe w δ) (i : Fin k) (x : ι) :
    ∑ A, bern (fun a => η * w a) A *
      (nextDegree w η A i x - (1 - η) / quiet w η (star i x) * (∑ e ∈ star i x, w e) *
        (if Disjoint A (star i x) then 1 else 0)) ^ 2 ≤
      (∑ e ∈ star i x, w e) * (momentConst k * δ) := by
  set c := (1 - η) / quiet w η (star i x) with hcdef
  have hexp : ∀ A, bern (fun a => η * w a) A * (nextDegree w η A i x -
      c * (∑ e ∈ star i x, w e) * (if Disjoint A (star i x) then 1 else 0)) ^ 2 =
      ∑ e ∈ star i x, ∑ f ∈ star i x, bern (fun a => η * w a) A *
        ((nextWeight w η A e - c * w e * (if Disjoint A (star i x) then 1 else 0)) *
          (nextWeight w η A f - c * w f * (if Disjoint A (star i x) then 1 else 0))) := by
    intro A
    simp only [← Finset.mul_sum]
    rw [← Finset.sum_mul, ← sq, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      nextDegree]
  rw [Finset.sum_congr rfl fun A _ => hexp A, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  rw [Finset.sum_comm]
  have he' := mem_star.1 he
  calc ∑ f ∈ star i x, ∑ A, bern (fun a => η * w a) A *
        ((nextWeight w η A e - c * w e * (if Disjoint A (star i x) then 1 else 0)) *
          (nextWeight w η A f - c * w f * (if Disjoint A (star i x) then 1 else 0)))
      ≤ ∑ f ∈ star i x, w e * w f * (2 ^ k *
          ((k : ℝ) ^ 2 * δ + if ∃ j, j ≠ i ∧ f j = e j then 1 else 0)) := by
        refine Finset.sum_le_sum fun f hf => (h.pair_moment he' (mem_star.1 hf)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h.nonneg e) (h.nonneg f))
        exact mul_le_mul_of_nonneg_left (h.one_sub_quiet_le hδ hc (mem_star.1 hf)) (by positivity)
    _ = w e * (2 ^ k * ((k : ℝ) ^ 2 * δ * ∑ f ∈ star i x, w f +
          ∑ f ∈ (star i x).filter (fun f => ∃ j, j ≠ i ∧ f j = e j), w f)) := by
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
    _ ≤ w e * (momentConst k * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (h.nonneg e)
        rw [momentConst, mul_assoc ((2 : ℝ) ^ k)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : ∑ f ∈ (star i x).filter (fun f => ∃ j, j ≠ i ∧ f j = e j), w f ≤
            ((Finset.univ : Finset (Fin k)).filter fun j => j ≠ i).card * δ := by
          refine sum_le_card_mul_of_cover h.nonneg _
            (fun j => Finset.univ.filter fun g => g i = x ∧ g j = e j) ?_ ?_
          · intro g hg
            obtain ⟨hg1, j, hj, hgj⟩ := Finset.mem_filter.1 hg
            exact ⟨j, by simp [hj], by simp [mem_star.1 hg1, hgj]⟩
          · intro j hj
            exact hc i j x (e j) (Finset.mem_filter.1 hj).2.symm
        have h2 : (((Finset.univ : Finset (Fin k)).filter fun j => j ≠ i).card : ℝ) ≤ k := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin k)) fun j => j ≠ i
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        have h3 : (k : ℝ) ^ 2 * δ * ∑ f ∈ star i x, w f ≤ (k : ℝ) ^ 2 * δ :=
          mul_le_of_le_one_right (by positivity) (h.degree i x)
        linarith [mul_le_mul_of_nonneg_right h2 hδ]

/-- The expected excess at a vertex is a small multiple of its degree. -/
lemma mean_excess (h : RoundInput w η) (hδ : 0 ≤ δ) (hc : CodegreeLe w δ) {s : ℝ} (hs : 0 < s)
    (hs1 : s ≤ 1) (hδs : δ ≤ s ^ 2) (i : Fin k) (x : ι) :
    ∑ A, bern (fun a => η * w a) A * max (nextDegree w η A i x - 1) 0 ≤
      (momentConst k + 1) * s * ∑ e ∈ star i x, w e := by
  set D := ∑ e ∈ star i x, w e with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun e _ => h.nonneg e
  have hD1 : D ≤ 1 := h.degree i x
  have hpv := h.quiet_pos (star i x)
  have hc1 : (1 - η) / quiet w η (star i x) ≤ 1 := (div_le_one hpv).2 (h.le_quiet_star i x)
  have hm : ∀ A : Finset (Fin k → ι), (1 - η) / quiet w η (star i x) * D *
      (if Disjoint A (star i x) then 1 else 0) ≤ D := by
    intro A
    split_ifs
    · rw [mul_one]
      exact mul_le_of_le_one_left hD0 hc1
    · simpa using hD0
  have hsm := h.second_moment hδ hc i x
  rw [← hD] at hsm
  calc ∑ A, bern (fun a => η * w a) A * max (nextDegree w η A i x - 1) 0
      ≤ ∑ A, bern (fun a => η * w a) A * ((nextDegree w η A i x -
          (1 - η) / quiet w η (star i x) * D * (if Disjoint A (star i x) then 1 else 0)) ^ 2 /
            (2 * s) + s * D) :=
        Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
          (excess_le (hm A) hD0 hD1 hs hs1)
          (bern_nonneg (fun a => mul_nonneg h.rate_pos.le (h.nonneg a)) h.rate_mul_le_one A)
    _ = (∑ A, bern (fun a => η * w a) A * (nextDegree w η A i x -
          (1 - η) / quiet w η (star i x) * D * (if Disjoint A (star i x) then 1 else 0)) ^ 2) /
            (2 * s) + s * D := by
        simp only [mul_add, Finset.sum_add_distrib, ← mul_div_assoc]
        rw [← Finset.sum_div, ← Finset.sum_mul, sum_bern, one_mul]
    _ ≤ D * (momentConst k * s ^ 2) / (2 * s) + s * D := by
        gcongr
        refine hsm.trans ?_
        gcongr
        exact momentConst_nonneg k
    _ ≤ (momentConst k + 1) * s * D := by
        have h1 : D * (momentConst k * s ^ 2) / (2 * s) = momentConst k * s * D / 2 := by
          field_simp
        rw [h1]
        have : 0 ≤ momentConst k * s * D :=
          mul_nonneg (mul_nonneg (momentConst_nonneg k) hs.le) hD0
        linarith

/-- New degrees are nonnegative. -/
lemma nextDegree_nonneg (h : RoundInput w η) (A : Finset (Fin k → ι)) (i : Fin k) (x : ι) :
    0 ≤ nextDegree w η A i x :=
  Finset.sum_nonneg fun e _ => h.nextWeight_nonneg A e

/-- Trimmed weights stay nonnegative. -/
lemma trimmed_nonneg (h : RoundInput w η) (A : Finset (Fin k → ι)) (e : Fin k → ι) :
    0 ≤ trimmed w η A e :=
  mul_nonneg (h.nextWeight_nonneg A e) (Finset.prod_nonneg fun _ _ => by positivity)

/-- Trimming at one vertex of an edge is enough to bound the trimmed weight. -/
lemma trimmed_le_vertex (h : RoundInput w η) (A : Finset (Fin k → ι)) (e : Fin k → ι)
    (i : Fin k) :
    trimmed w η A e ≤ nextWeight w η A e * (max 1 (nextDegree w η A i (e i)))⁻¹ := by
  refine mul_le_mul_of_nonneg_left ?_ (h.nextWeight_nonneg A e)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ ?_ ?_)
  · exact fun _ _ => by positivity
  · exact fun _ _ => inv_le_one_of_one_le₀ (le_max_left _ _)

/-- Trimming only lowers weights, so codegrees do not grow. -/
lemma trimmed_le (h : RoundInput w η) (A : Finset (Fin k → ι)) (e : Fin k → ι) :
    trimmed w η A e ≤ nextWeight w η A e := by
  refine mul_le_of_le_one_right (h.nextWeight_nonneg A e) (Finset.prod_le_one₀ ?_ ?_)
  · exact fun _ _ => by positivity
  · exact fun _ _ => inv_le_one_of_one_le₀ (le_max_left _ _)

/-- Trimming restores the degree condition, so the next round can start. -/
lemma trimmed_degree (h : RoundInput w η) (A : Finset (Fin k → ι)) (i : Fin k) (x : ι) :
    ∑ e ∈ star i x, trimmed w η A e ≤ 1 := by
  calc ∑ e ∈ star i x, trimmed w η A e
      ≤ ∑ e ∈ star i x, nextWeight w η A e * (max 1 (nextDegree w η A i x))⁻¹ := by
        refine Finset.sum_le_sum fun e he => ?_
        have := h.trimmed_le_vertex A e i
        rwa [mem_star.1 he] at this
    _ = nextDegree w η A i x * (max 1 (nextDegree w η A i x))⁻¹ := by
        rw [← Finset.sum_mul, nextDegree]
    _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        exact le_max_right _ _

/-- The weight lost to trimming is at most the total excess. -/
lemma trimmed_loss (h : RoundInput w η) (A : Finset (Fin k → ι)) :
    ∑ e, (nextWeight w η A e - trimmed w η A e) ≤
      ∑ i, ∑ x, max (nextDegree w η A i x - 1) 0 := by
  calc ∑ e, (nextWeight w η A e - trimmed w η A e)
      ≤ ∑ e, ∑ i, nextWeight w η A e * (1 - (max 1 (nextDegree w η A i (e i)))⁻¹) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [← Finset.mul_sum, trimmed]
        have h1 := one_sub_sum_le_prod (Finset.univ : Finset (Fin k))
          (x := fun i => 1 - (max 1 (nextDegree w η A i (e i)))⁻¹)
          (fun i _ => sub_nonneg.2 (inv_le_one_of_one_le₀ (le_max_left _ _)))
          (fun i _ => by
            have : 0 ≤ (max 1 (nextDegree w η A i (e i)))⁻¹ := by positivity
            linarith)
        simp only [sub_sub_cancel] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (h.nextWeight_nonneg A e)
        linarith
    _ = ∑ i, ∑ x, ∑ e ∈ star i x,
          nextWeight w η A e * (1 - (max 1 (nextDegree w η A i (e i)))⁻¹) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (sum_star _ i).symm
    _ ≤ ∑ i, ∑ x, max (nextDegree w η A i x - 1) 0 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
        have h1 : ∑ e ∈ star i x,
            nextWeight w η A e * (1 - (max 1 (nextDegree w η A i (e i)))⁻¹) =
            nextDegree w η A i x * (1 - (max 1 (nextDegree w η A i x))⁻¹) := by
          rw [nextDegree, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e he => ?_
          rw [mem_star.1 he, nextDegree]
        rw [h1]
        rcases le_total (nextDegree w η A i x) 1 with hX | hX
        · rw [max_eq_left hX]
          simp
        · rw [max_eq_right hX, mul_sub, mul_inv_cancel₀ (by linarith), mul_one]
          exact le_max_left _ _

/-- The expected trimming loss is a small multiple of the total weight. -/
lemma mean_trimmed_loss (h : RoundInput w η) (hδ : 0 ≤ δ) (hc : CodegreeLe w δ) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hδs : δ ≤ s ^ 2) :
    ∑ A, bern (fun a => η * w a) A * ∑ e, (nextWeight w η A e - trimmed w η A e) ≤
      k * (momentConst k + 1) * s * ∑ e, w e := by
  calc ∑ A, bern (fun a => η * w a) A * ∑ e, (nextWeight w η A e - trimmed w η A e)
      ≤ ∑ A, bern (fun a => η * w a) A * ∑ i, ∑ x, max (nextDegree w η A i x - 1) 0 :=
        Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h.trimmed_loss A)
          (bern_nonneg (fun a => mul_nonneg h.rate_pos.le (h.nonneg a)) h.rate_mul_le_one A)
    _ = ∑ i, ∑ x, ∑ A, bern (fun a => η * w a) A * max (nextDegree w η A i x - 1) 0 := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ i : Fin k, ∑ x, (momentConst k + 1) * s * ∑ e ∈ star i x, w e :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
          h.mean_excess hδ hc hs hs1 hδs i x
    _ = k * (momentConst k + 1) * s * ∑ e, w e := by
        simp only [← Finset.mul_sum, sum_star]
        simp
        ring

/-- An edge is accepted with probability at least its activation probability, up to the relative
loss `k * η` from competitors. -/
lemma mean_accept (h : RoundInput w η) (e : Fin k → ι) :
    η * w e * (1 - k * η) ≤ ∑ A, bern (fun a => η * w a) A *
      (if e ∈ A ∧ Disjoint A ((touch e).erase e) then 1 else 0) := by
  rw [sum_bern_mem_disjoint _ (Finset.notMem_erase e _)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h.rate_pos.le (h.nonneg e))
  have h1 : ∑ a ∈ (touch e).erase e, w a ≤ ((Finset.univ : Finset (Fin k)).card : ℝ) * 1 := by
    refine sum_le_card_mul_of_cover h.nonneg _ (fun i => star i (e i)) ?_ ?_
    · intro g hg
      obtain ⟨i, hi⟩ := mem_touch.1 (Finset.mem_of_mem_erase hg)
      exact ⟨i, Finset.mem_univ i, mem_star.2 hi⟩
    · exact fun i _ => h.degree i (e i)
  rw [Finset.card_univ, Fintype.card_fin, mul_one] at h1
  have h2 := h.le_quiet ((touch e).erase e)
  have h3 := mul_le_mul_of_nonneg_left h1 h.rate_pos.le
  change _ ≤ quiet w η ((touch e).erase e)
  linarith

end RoundInput

end SharpLossBarrierAveragingAnyFixedNumberJointly
