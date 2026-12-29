/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Rows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packings of high tuples are rare

Section 1 of the written proof shows that a family of row-disjoint high tuples is small, by a
bounded difference inequality for the largest such family. Here a union bound over all families of
tuples that use pairwise different blocks gives the same conclusion directly.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

/-- The sign that belongs to a truth value. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

theorem boolSign_eq (b : Bool) : boolSign b = 1 ∨ boolSign b = -1 := by
  cases b <;> simp [boolSign]

/-- The data of one tuple of signed rows: a unit and a sign for each model in `κ`. -/
abbrev RowChoice (κ : Type) (c d : ℕ) : Type := κ → (Fin c × Fin d) × Bool

/-- The tuple of signed scaled rows that belongs to a choice, in hidden layer `j`. -/
def chosenRows {k L c d : ℕ} {κ : Type} (ι : κ → Fin k) (j : Fin L) (τ : RowChoice κ c d)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) : κ → Fin d → ℝ :=
  fun i => signedRow (ι i, j, (τ i).1.1) (τ i).1.2 (boolSign (τ i).2) F

section

variable {k L c d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The probability that all the tuples of one family with pairwise different blocks are high. -/
theorem measure_family_le (hd : 1 ≤ d) (ι : κ → Fin k) (hι : Function.Injective ι) (j : Fin L)
    (H : Set (κ → Fin d → ℝ)) (hH : MeasurableSet H) {B : Finset (Fin c)}
    (f : {b // b ∈ B} → RowChoice κ c d)
    (hf : ∀ i, Function.Injective fun b => (f b i).1.1) :
    (haarStackLaw k L c d) {F | ∀ b, chosenRows ι j (f b) F ∈ H} =
      (Measure.pi (fun _ : κ => sphereLaw d) H) ^ B.card := by
  let e : {b // b ∈ B} × κ → Fin k × Fin L × Fin c := fun p => (ι p.2, j, (f p.1 p.2).1.1)
  have he : Function.Injective e := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h1, -, h2⟩ := h
    have hi := hι h1
    subst hi
    exact Prod.ext (hf i h2) rfl
  have hind := iIndepFun_rows hd e he (fun p => (f p.1 p.2).1.2) (fun p => boolSign (f p.1 p.2).2)
    fun p => boolSign_eq _
  have hmap := map_rows_one hd e he (fun p => (f p.1 p.2).1.2)
    (fun p => boolSign (f p.1 p.2).2) fun p => boolSign_eq _
  have h1 := hind.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => H) fun _ _ => hH
  have h2 : {F | ∀ b, chosenRows ι j (f b) F ∈ H} = ⋂ b ∈ (Finset.univ : Finset {b // b ∈ B}),
      (fun F (i : κ) => signedRow (d := d) (e (b, i)) ((f b i).1.2) (boolSign (f b i).2) F) ⁻¹'
        H := by
    ext F
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, true_implies, Set.mem_preimage]
    rfl
  rw [h2, h1]
  have h3 : ∀ b : {b // b ∈ B}, (haarStackLaw k L c d)
      ((fun F (i : κ) => signedRow (d := d) (e (b, i)) ((f b i).1.2) (boolSign (f b i).2) F) ⁻¹'
        H) = Measure.pi (fun _ : κ => sphereLaw d) H := by
    intro b
    rw [← hmap b, Measure.map_apply _ hH]
    exact Measurable.of_eval fun i => measurable_signedRow _ _ _
  rw [Finset.prod_congr rfl fun b _ => h3 b]
  simp

/-- The choices whose row for the model `i₀` lies in block `b`. -/
def anchored (i₀ : κ) (b : Fin c) : Finset (RowChoice κ c d) :=
  Fintype.piFinset fun i => if i = i₀ then ({b} ×ˢ Finset.univ) ×ˢ Finset.univ else Finset.univ

theorem mem_anchored {i₀ : κ} {b : Fin c} {τ : RowChoice κ c d} :
    τ ∈ anchored i₀ b ↔ (τ i₀).1.1 = b := by
  rw [anchored, Fintype.mem_piFinset]
  constructor
  · intro h
    have h1 := h i₀
    rw [ite_eq_left rfl, Finset.mem_product, Finset.mem_product, Finset.mem_singleton] at h1
    exact h1.1.1
  · intro h i
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl, Finset.mem_product, Finset.mem_product, Finset.mem_singleton]
      exact ⟨⟨h, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · rw [ite_eq_right hi]
      exact Finset.mem_univ _

theorem card_anchored (i₀ : κ) (b : Fin c) :
    ((anchored (d := d) i₀ b).card : ℝ) = 2 * d * (2 * c * d) ^ (Fintype.card κ - 1) := by
  have h : ∀ i, ((if i = i₀ then ({b} ×ˢ Finset.univ) ×ˢ Finset.univ else Finset.univ :
      Finset ((Fin c × Fin d) × Bool)).card) = if i = i₀ then d * 2 else c * d * 2 := by
    intro i
    split_ifs <;> simp [Finset.card_product]
  rw [anchored, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ite_eq_left rfl,
    Finset.prod_congr rfl (g := fun _ => c * d * 2) fun i hi =>
      ite_eq_right (Finset.ne_of_mem_erase hi), Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ]
  push_cast
  ring

/-- There is a family of at least `M` tuples in `H` with pairwise different blocks. -/
def HasPacking (ι : κ → Fin k) (j : Fin L) (i₀ : κ) (H : Set (κ → Fin d → ℝ)) (M : ℕ)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) : Prop :=
  ∃ B : Finset (Fin c), M ≤ B.card ∧ ∃ f : {b // b ∈ B} → RowChoice κ c d,
    (∀ b, f b ∈ anchored i₀ b.1) ∧ (∀ i, Function.Injective fun b => (f b i).1.1) ∧
    ∀ b, chosenRows ι j (f b) F ∈ H

/-- The union bound over all families, which replaces the concentration step of Section 1. The
subsets of blocks are summed with an exponential weight. -/
theorem measure_hasPacking_le (hd : 1 ≤ d) (ι : κ → Fin k) (hι : Function.Injective ι) (j : Fin L)
    (i₀ : κ) (H : Set (κ → Fin d → ℝ)) (hH : MeasurableSet H) (M : ℕ) {π : ℝ} (hπ0 : 0 ≤ π)
    (hπ : Measure.pi (fun _ : κ => sphereLaw d) H ≤ ENNReal.ofReal π) :
    (haarStackLaw k L c d).real {F | HasPacking ι j i₀ H M F} ≤
      Real.exp (-M + c * (Real.exp 1 * (2 * d * (2 * c * d) ^ (Fintype.card κ - 1) * π))) := by
  classical
  set q : ℝ := 2 * d * (2 * c * d) ^ (Fintype.card κ - 1) with hq
  have hq0 : 0 ≤ q := by positivity
  let E : (B : Finset (Fin c)) → ({b // b ∈ B} → RowChoice κ c d) →
      Set (Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) := fun B f =>
    {F | (∀ i, Function.Injective fun b => (f b i).1.1) ∧ ∀ b, chosenRows ι j (f b) F ∈ H}
  have hE : ∀ B f, (haarStackLaw k L c d).real (E B f) ≤ π ^ B.card := by
    intro B f
    by_cases hf : ∀ i, Function.Injective fun b => (f b i).1.1
    · have h1 : E B f = {F | ∀ b, chosenRows ι j (f b) F ∈ H} := by
        ext F; simp only [E, Set.mem_ofPred_eq]; exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
      rw [h1, measureReal_def, measure_family_le hd ι hι j H hH f hf]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      rw [ENNReal.ofReal_pow hπ0]
      exact pow_le_pow_left' hπ _
    · have h1 : E B f = ∅ := by
        ext F
        simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hf h.1
      rw [h1, measureReal_empty]
      positivity
  have hsub : {F | HasPacking ι j i₀ H M F} ⊆
      ⋃ B ∈ (Finset.univ : Finset (Finset (Fin c))).filter fun B => M ≤ B.card,
        ⋃ f ∈ Fintype.piFinset fun b : {b // b ∈ B} => anchored (d := d) i₀ b.1, E B f := by
    rintro F ⟨B, hB, f, h1, h2, h3⟩
    simp only [Set.mem_iUnion]
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, f, Fintype.mem_piFinset.mpr h1, h2, h3⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hB : ∀ B ∈ (Finset.univ : Finset (Finset (Fin c))).filter fun B => M ≤ B.card,
      (haarStackLaw k L c d).real (⋃ f ∈ Fintype.piFinset fun b : {b // b ∈ B} =>
        anchored (d := d) i₀ b.1, E B f) ≤ Real.exp (-M) * (Real.exp 1 * (q * π)) ^ B.card := by
    intro B hB
    have hM : M ≤ B.card := (Finset.mem_filter.mp hB).2
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun f _ => hE B f).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
    push_cast
    simp only [card_anchored]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← hq, ← mul_pow,
      mul_pow (Real.exp 1), ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    refine le_mul_of_one_le_left (by positivity) (Real.one_le_exp ?_)
    have : (M : ℝ) ≤ B.card := by exact_mod_cast hM
    linarith
  refine (Finset.sum_le_sum hB).trans ?_
  have h4 : ∑ B ∈ (Finset.univ : Finset (Finset (Fin c))).filter fun B => M ≤ B.card,
      Real.exp (-M) * (Real.exp 1 * (q * π)) ^ B.card ≤
      ∑ B : Finset (Fin c), Real.exp (-M) * (Real.exp 1 * (q * π)) ^ B.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  refine h4.trans ?_
  rw [← Finset.mul_sum, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h5 := Finset.prod_one_add (s := (Finset.univ : Finset (Fin c)))
    (f := fun _ => Real.exp 1 * (q * π))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h5
  rw [← h5, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith [Real.add_one_le_exp (Real.exp 1 * (q * π))]

/-- A set of units that contains no large family with pairwise different blocks is small. This is
the greedy choice behind the statement that changing one block costs at most `d` tuples. -/
theorem card_le_of_not_hasPacking (ι : κ → Fin k) (j : Fin L) (i₀ : κ) (H : Set (κ → Fin d → ℝ))
    (M : ℕ) (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (τ : Fin c × Fin d → RowChoice κ c d) (hτ : ∀ i, Function.Injective fun x => (τ x i).1)
    (V : Finset (Fin c × Fin d)) (hV : ∀ x ∈ V, chosenRows ι j (τ x) F ∈ H)
    (hpack : ¬ HasPacking ι j i₀ H M F) : V.card ≤ M * (Fintype.card κ * d) := by
  classical
  let good : Finset (Finset (Fin c × Fin d)) := V.powerset.filter fun D =>
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ i, (τ x i).1.1 ≠ (τ y i).1.1
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image good Finset.card
    ⟨∅, by simp [good]⟩
  simp only [good, Finset.mem_filter, Finset.mem_powerset] at hD hmax
  obtain ⟨hDV, hDd⟩ := hD
  have hcover : V ⊆ D.biUnion fun y => Finset.univ.biUnion fun i : κ =>
      Finset.univ.filter fun x => (τ x i).1.1 = (τ y i).1.1 := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    have hxD : x ∉ D := fun h => hcon x h i₀ rfl
    have h1 := hmax (insert x D) ⟨Finset.insert_subset hx hDV, by
      intro u hu v hv huv i
      rcases Finset.mem_insert.mp hu with hu1 | hu1 <;>
        rcases Finset.mem_insert.mp hv with hv1 | hv1
      · exact absurd (hu1.trans hv1.symm) huv
      · rw [hu1]; exact hcon v hv1 i
      · rw [hv1]; exact fun h => hcon u hu1 i h.symm
      · exact hDd u hu1 v hv1 huv i⟩
    rw [Finset.card_insert_of_notMem hxD] at h1
    omega
  have hfib : ∀ y i, (Finset.univ.filter fun x => (τ x i).1.1 = (τ y i).1.1).card ≤ d := by
    intro y i
    have h1 : (Finset.univ.filter fun x => (τ x i).1.1 = (τ y i).1.1).card ≤
        (({(τ y i).1.1} : Finset (Fin c)) ×ˢ (Finset.univ : Finset (Fin d))).card := by
      refine Finset.card_le_card_of_injOn (fun x => (τ x i).1) ?_ ((hτ i).injOn)
      intro x hx
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_singleton.mpr h2, Finset.mem_univ _⟩)
    simpa using h1
  have hcard : V.card ≤ D.card * (Fintype.card κ * d) := by
    refine (Finset.card_le_card hcover).trans ?_
    refine Finset.card_biUnion_le_card_mul _ _ _ fun y _ => ?_
    exact Finset.card_biUnion_le_card_mul _ _ _ fun i _ => hfib y i
  refine hcard.trans (Nat.mul_le_mul_right _ ?_)
  by_contra hlt
  push Not at hlt
  refine hpack ⟨D.image fun x => (τ x i₀).1.1, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hlt.le
    · intro x hx y hy hxy
      by_contra hne
      exact hDd x hx y hy hne i₀ hxy
  · have hpre : ∀ b : {b // b ∈ D.image fun x => (τ x i₀).1.1}, ∃ x ∈ D, (τ x i₀).1.1 = b.1 :=
      fun b => Finset.mem_image.mp b.2
    choose g hgD hg using hpre
    refine ⟨fun b => τ (g b), fun b => mem_anchored.mpr (hg b), fun i b b' h => ?_,
      fun b => hV _ (hDV (hgD b))⟩
    by_contra hne
    have hgne : g b ≠ g b' := fun h' => hne (Subtype.ext (by rw [← hg b, ← hg b', h']))
    exact hDd _ (hgD b) _ (hgD b') hgne i h

end

end SharpLossBarrierAveragingAnyFixedNumberJointly
