/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent activations as finite sums

One round of the nibble activates each edge independently. The random active set is a `Finset`,
its law is the weight `bern x`, and every expectation is a finite sum over all finsets. This file
computes the two probabilities that the round uses, and gives the product bounds behind them.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The probability that the active set is exactly `A` when each `a` is active independently with
probability `x a`. -/
def bern (x : α → ℝ) (A : Finset α) : ℝ := (∏ a ∈ A, x a) * ∏ a ∈ Aᶜ, (1 - x a)

/-- Lets expectations be compared term by term. -/
lemma bern_nonneg {x : α → ℝ} (h0 : ∀ a, 0 ≤ x a) (h1 : ∀ a, x a ≤ 1) (A : Finset α) :
    0 ≤ bern x A :=
  mul_nonneg (Finset.prod_nonneg fun a _ => h0 a)
    (Finset.prod_nonneg fun a _ => sub_nonneg.2 (h1 a))

/-- The product expansion that turns independence into a product formula. -/
lemma sum_prod_mul_prod_compl (f g : α → ℝ) :
    ∑ A : Finset α, (∏ a ∈ A, f a) * ∏ a ∈ Aᶜ, g a = ∏ a, (f a + g a) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun A _ => by rw [Finset.compl_eq_univ_sdiff]

/-- The weights `bern x` form a probability law. -/
lemma sum_bern (x : α → ℝ) : ∑ A, bern x A = 1 := by
  simp only [bern]
  rw [sum_prod_mul_prod_compl]
  simp

/-- The survival probability of the round: no element of `S` is active. -/
lemma sum_bern_disjoint (x : α → ℝ) (S : Finset α) :
    ∑ A, bern x A * (if Disjoint A S then 1 else 0) = ∏ a ∈ S, (1 - x a) := by
  have h : ∀ A : Finset α, bern x A * (if Disjoint A S then 1 else 0) =
      (∏ a ∈ A, if a ∈ S then 0 else x a) * ∏ a ∈ Aᶜ, (1 - x a) := by
    intro A
    by_cases hd : Disjoint A S
    · have : (∏ a ∈ A, if a ∈ S then 0 else x a) = ∏ a ∈ A, x a :=
        Finset.prod_congr rfl fun a ha => by simp [Finset.disjoint_left.1 hd ha]
      simp [hd, bern, this]
    · obtain ⟨a, ha, haS⟩ := Finset.not_disjoint_iff.1 hd
      have : (∏ a ∈ A, if a ∈ S then 0 else x a) = 0 :=
        Finset.prod_eq_zero ha (by simp [haS])
      simp [hd, this]
  rw [Finset.sum_congr rfl fun A _ => h A, sum_prod_mul_prod_compl,
    ← Finset.prod_subset (Finset.subset_univ S)]
  · exact Finset.prod_congr rfl fun a ha => by simp [ha]
  · intro a _ ha
    simp [ha]

/-- The acceptance probability of the round: `e` is active and nothing in `S` is. -/
lemma sum_bern_mem_disjoint (x : α → ℝ) {S : Finset α} {e : α} (he : e ∉ S) :
    ∑ A, bern x A * (if e ∈ A ∧ Disjoint A S then 1 else 0) = x e * ∏ a ∈ S, (1 - x a) := by
  have h1 := sum_bern_disjoint x S
  have h2 := sum_bern_disjoint x (insert e S)
  rw [Finset.prod_insert he] at h2
  have h3 : ∀ A : Finset α, bern x A * (if e ∈ A ∧ Disjoint A S then 1 else 0) =
      bern x A * (if Disjoint A S then 1 else 0) -
        bern x A * (if Disjoint A (insert e S) then 1 else 0) := by
    intro A
    by_cases ha : e ∈ A <;> by_cases hd : Disjoint A S <;>
      simp [ha, hd, Finset.disjoint_insert_right]
  rw [Finset.sum_congr rfl fun A _ => h3 A, Finset.sum_sub_distrib, h1, h2]
  ring

omit [Fintype α] [DecidableEq α] in
/-- The union bound for the competing activations, in product form. -/
lemma one_sub_sum_le_prod {x : α → ℝ} (S : Finset α) (h0 : ∀ a ∈ S, 0 ≤ x a)
    (h1 : ∀ a ∈ S, x a ≤ 1) : 1 - ∑ a ∈ S, x a ≤ ∏ a ∈ S, (1 - x a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun b hb => h0 b (Finset.mem_insert_of_mem hb))
      fun b hb => h1 b (Finset.mem_insert_of_mem hb)
    have hs : 0 ≤ ∑ b ∈ S, x b :=
      Finset.sum_nonneg fun b hb => h0 b (Finset.mem_insert_of_mem hb)
    have ha0 := h0 a (Finset.mem_insert_self a S)
    have ha1 := h1 a (Finset.mem_insert_self a S)
    nlinarith [mul_le_mul_of_nonneg_left ih' (sub_nonneg.2 ha1), mul_nonneg ha0 hs]

omit [Fintype α] in
/-- Survival of an edge is at least the product of the survival bounds of its vertices. -/
lemma prod_prod_le_prod_biUnion {β : Type*} [DecidableEq β] {f : α → ℝ} (h0 : ∀ a, 0 < f a)
    (h1 : ∀ a, f a ≤ 1) (s : Finset β) (t : β → Finset α) :
    ∏ i ∈ s, ∏ a ∈ t i, f a ≤ ∏ a ∈ s.biUnion t, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.biUnion_insert]
    have hu := Finset.prod_union_inter (s₁ := t b) (s₂ := s.biUnion t) (f := f)
    have hi : ∏ a ∈ t b ∩ s.biUnion t, f a ≤ 1 :=
      Finset.prod_le_one₀ (fun a _ => (h0 a).le) fun a _ => h1 a
    have hp : 0 ≤ ∏ a ∈ t b ∪ s.biUnion t, f a := Finset.prod_nonneg fun a _ => (h0 a).le
    calc (∏ a ∈ t b, f a) * ∏ i ∈ s, ∏ a ∈ t i, f a
        ≤ (∏ a ∈ t b, f a) * ∏ a ∈ s.biUnion t, f a :=
          mul_le_mul_of_nonneg_left ih (Finset.prod_nonneg fun a _ => (h0 a).le)
      _ = (∏ a ∈ t b ∪ s.biUnion t, f a) * ∏ a ∈ t b ∩ s.biUnion t, f a := hu.symm
      _ ≤ ∏ a ∈ t b ∪ s.biUnion t, f a := mul_le_of_le_one_right hp hi

end SharpLossBarrierAveragingAnyFixedNumberJointly
