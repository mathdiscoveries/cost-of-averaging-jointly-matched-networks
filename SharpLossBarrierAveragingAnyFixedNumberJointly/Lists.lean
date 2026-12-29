/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second moments of the weights on independent lists

For `k` independent lists of `m` samples, Section 3 of the written proof weights the tuple `e` by
`W(z_e) / m^(k-1)`. This file bounds the expected product of the weights of two tuples by the
conditional bound on the entries that they share, which is the source of estimate (8).
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

section

variable {k m : ℕ} {E : Type} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

/-- The law of one tuple of independent samples. -/
abbrev tupleLaw (k : ℕ) (ν : Measure E) : Measure (Fin k → E) := Measure.pi fun _ => ν

/-- The law of `k` independent lists of `m` samples. -/
abbrev listLaw (k m : ℕ) (ν : Measure E) : Measure (Fin k → Fin m → E) :=
  Measure.pi fun _ => Measure.pi fun _ => ν

/-- The tuple of samples that belongs to the edge `e`. -/
def pick (e : Fin k → Fin m) (y : Fin k → Fin m → E) : Fin k → E := fun i => y i (e i)

@[fun_prop]
theorem measurable_pick (e : Fin k → Fin m) : Measurable (pick (E := E) e) :=
  Measurable.of_eval fun i => (measurable_pi_apply (e i)).comp (measurable_pi_apply i)

theorem map_pick (e : Fin k → Fin m) : Measure.map (pick e) (listLaw k m ν) = tupleLaw k ν := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin k => Measure.pi fun _ : Fin m => ν)
    (f := fun i (v : Fin m → E) => v (e i)) fun i => (measurable_pi_apply (e i)).aemeasurable
  rw [show (pick e : (Fin k → Fin m → E) → _) = fun y i => y i (e i) from rfl, h]
  congr
  funext i
  exact (measurePreserving_eval (fun _ : Fin m => ν) (e i)).map_eq

/-- The coordinates of `z` on the shared entries, and those of `z'` elsewhere. -/
def glue (A : Finset (Fin k)) (z z' : Fin k → E) : Fin k → E := fun i => if i ∈ A then z i else z' i

/-- The entries that two edges share. -/
def agree (e f : Fin k → Fin m) : Finset (Fin k) := Finset.univ.filter fun i => e i = f i

omit [MeasurableSpace E] in
theorem glue_apply (A : Finset (Fin k)) (z z' : Fin k → E) (i : Fin k) :
    glue A z z' i = if i ∈ A then z i else z' i := rfl

theorem measurable_glue (A : Finset (Fin k)) :
    Measurable fun p : (Fin k → E) × (Fin k → E) => glue A p.1 p.2 := by
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ A
  · simp only [glue, hi, ite_true]; fun_prop
  · simp only [glue, hi, ite_false]; fun_prop

/-- Two entries of one list: equal positions give equal samples, and different positions give
independent samples. -/
theorem map_two_entries (a b : Fin m) :
    Measure.map (fun v : Fin m → E => (v a, v b)) (Measure.pi fun _ => ν) =
      Measure.map (fun p : E × E => (p.1, if a = b then p.1 else p.2)) (ν.prod ν) := by
  by_cases hab : a = b
  · subst hab
    simp only [ite_true]
    have h1 : (fun v : Fin m → E => (v a, v a)) = (fun x : E => (x, x)) ∘ fun v => v a := rfl
    have h2 : (fun p : E × E => (p.1, p.1)) = (fun x : E => (x, x)) ∘ Prod.fst := rfl
    have hd : Measurable fun x : E => (x, x) := by fun_prop
    rw [h1, h2, ← Measure.map_map hd (measurable_pi_apply a), ← Measure.map_map hd measurable_fst,
      (measurePreserving_eval (fun _ : Fin m => ν) a).map_eq, Measure.map_fst_prod, measure_univ,
      one_smul]
  · simp only [hab, ite_false]
    have h1 : iIndepFun (fun (i : Fin m) (v : Fin m → E) => v i) (Measure.pi fun _ => ν) :=
      iIndepFun_pi (X := fun _ (x : E) => x) fun _ => measurable_id.aemeasurable
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
      (measurable_pi_apply b).aemeasurable).mp (h1.indepFun hab)
    rw [h2, (measurePreserving_eval (fun _ : Fin m => ν) a).map_eq,
      (measurePreserving_eval (fun _ : Fin m => ν) b).map_eq]
    exact (Measure.map_id).symm

/-- The joint law of the samples of two edges. -/
theorem map_pick_pair (e f : Fin k → Fin m) :
    Measure.map (fun y => (pick e y, pick f y)) (listLaw k m ν) =
      Measure.map (fun p : (Fin k → E) × (Fin k → E) => (p.1, glue (agree e f) p.1 p.2))
        ((tupleLaw k ν).prod (tupleLaw k ν)) := by
  let Φ := MeasurableEquiv.arrowProdEquivProdArrow E E (Fin k)
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ : Fin k => ν.prod ν)
      ((tupleLaw k ν).prod (tupleLaw k ν)) :=
    measurePreserving_arrowProdEquivProdArrow E E (Fin k) (fun _ => ν) fun _ => ν
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin k => Measure.pi fun _ : Fin m => ν)
    (f := fun i (v : Fin m → E) => (v (e i), v (f i))) fun i => by fun_prop
  have hm : ∀ i, Measurable fun p : E × E => (p.1, if e i = f i then p.1 else p.2) := fun i => by
    by_cases h : e i = f i
    · simp only [h, ite_true]; fun_prop
    · simp only [h, ite_false]; fun_prop
  have h2 := Measure.pi_map_pi (μ := fun _ : Fin k => ν.prod ν)
    (f := fun i (p : E × E) => (p.1, if e i = f i then p.1 else p.2))
    fun i => (hm i).aemeasurable
  simp only [map_two_entries] at h1
  rw [← h2] at h1
  have h3 := congrArg (Measure.map Φ) h1
  have hq : Measurable fun (x : Fin k → E × E) i =>
      ((x i).1, if e i = f i then (x i).1 else (x i).2) :=
    Measurable.of_eval fun i => (hm i).comp (measurable_pi_apply i)
  rw [Measure.map_map Φ.measurable (by fun_prop), Measure.map_map Φ.measurable hq] at h3
  rw [← hΦ.map_eq, Measure.map_map (measurable_fst.prodMk (measurable_glue _)) Φ.measurable]
  refine h3.trans ?_
  congr 1
  funext q
  refine Prod.ext rfl ?_
  funext i
  simp only [Φ, Function.comp, glue, agree, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem map_restrict_tuple (A : Finset (Fin k)) :
    Measure.map (fun (z : Fin k → E) (i : {i // i ∈ A}) => z i) (tupleLaw k ν) =
      Measure.pi fun _ : {i // i ∈ A} => ν := by
  have h := Measure.infinitePi_map_restrict (μ := fun _ : Fin k => ν) (I := A)
  rw [Measure.infinitePi_eq_pi] at h
  exact h

variable {W : (Fin k → E) → ENNReal} (hW : Measurable W) (h : ℕ → ENNReal)

include hW in
/-- The bound (7) of Section 3 applied to two edges: the shared entries carry the conditional
bound. -/
theorem lintegral_pair_le (hW1 : ∫⁻ z, W z ∂tupleLaw k ν ≤ 1) (h0 : h 0 = 1)
    (hcond : ∀ A : Finset (Fin k), A.Nonempty → ∀ φ : ({i // i ∈ A} → E) → ENNReal, Measurable φ →
      ∫⁻ z, φ (fun i => z i) * W z ∂tupleLaw k ν ≤
        h A.card * ∫⁻ u, φ u ∂(Measure.pi fun _ : {i // i ∈ A} => ν))
    (e f : Fin k → Fin m) :
    ∫⁻ y, W (pick e y) * W (pick f y) ∂listLaw k m ν ≤ h (agree e f).card := by
  set A := agree e f with hA
  have hpair : ∀ G : (Fin k → E) × (Fin k → E) → ENNReal, Measurable G →
      ∫⁻ y, G (pick e y, pick f y) ∂listLaw k m ν =
        ∫⁻ z, ∫⁻ z', G (z, glue A z z') ∂tupleLaw k ν ∂tupleLaw k ν := by
    intro G hG
    rw [← lintegral_map (f := G) hG ((measurable_pick e).prodMk (measurable_pick f)),
      map_pick_pair, lintegral_map hG (measurable_fst.prodMk (measurable_glue _))]
    exact lintegral_prod (fun p : (Fin k → E) × (Fin k → E) => G (p.1, glue A p.1 p.2))
      (hG.comp (measurable_fst.prodMk (measurable_glue _))).aemeasurable
  have h1 := hpair (fun p => W p.1 * W p.2) (by fun_prop)
  have h2 := hpair (fun p => W p.2) (by fun_prop)
  simp only at h1 h2
  have h3 : ∫⁻ y, W (pick f y) ∂listLaw k m ν ≤ 1 := by
    rw [← lintegral_map (f := W) hW (measurable_pick f), map_pick]
    exact hW1
  rw [h1]
  have hgm : ∀ z, Measurable fun z' : Fin k → E => W (glue A z z') := fun z =>
    hW.comp ((measurable_glue A).comp (measurable_const.prodMk measurable_id))
  have h4 : ∀ z, ∫⁻ z', W z * W (glue A z z') ∂tupleLaw k ν =
      W z * ∫⁻ z', W (glue A z z') ∂tupleLaw k ν := fun z => lintegral_const_mul _ (hgm z)
  simp only [h4]
  rcases A.eq_empty_or_nonempty with hAe | hAne
  · have h5 : ∀ z z' : Fin k → E, glue A z z' = z' := fun z z' => by
      funext i; simp [glue, hAe]
    simp only [h5]
    rw [lintegral_mul_const _ hW, hAe, Finset.card_empty, h0]
    exact mul_le_one' hW1 hW1
  · obtain ⟨i₀, hi₀⟩ := hAne
    have hglueA : Measurable fun p : ({i // i ∈ A} → E) × (Fin k → E) =>
        (fun i => if hi : i ∈ A then p.1 ⟨i, hi⟩ else p.2 i : Fin k → E) := by
      refine Measurable.of_eval fun i => ?_
      by_cases hi : i ∈ A
      · simp only [hi, dite_true]; fun_prop
      · simp only [hi, dite_false]; fun_prop
    let ψ : ({i // i ∈ A} → E) → ENNReal := fun u =>
      ∫⁻ z', W (fun i => if hi : i ∈ A then u ⟨i, hi⟩ else z' i) ∂tupleLaw k ν
    have hψ : Measurable ψ := (hW.comp hglueA).lintegral_prod_right'
    have h6 : ∀ z, ∫⁻ z', W (glue A z z') ∂tupleLaw k ν = ψ fun i => z i := by
      intro z
      refine lintegral_congr fun z' => ?_
      congr 1
    simp only [h6] at h2 ⊢
    have h7 := hcond A ⟨i₀, hi₀⟩ ψ hψ
    simp only [mul_comm (W _)]
    refine h7.trans ?_
    rw [← map_restrict_tuple ν A, lintegral_map hψ (Measurable.of_eval fun i =>
      measurable_pi_apply _), ← h2]
    exact mul_le_of_le_one_right' h3

end

section Count

variable {k m : ℕ}

/-- For a fixed edge there are at most `m^(k-|A|)` edges that share exactly the entries `A`. -/
theorem card_agree_le (e : Fin k → Fin m) (A : Finset (Fin k)) :
    (Finset.univ.filter fun f => agree e f = A).card ≤ m ^ (k - A.card) := by
  have h : (Finset.univ.filter fun f => agree e f = A) ⊆
      Fintype.piFinset fun i => if i ∈ A then {e i} else Finset.univ := by
    intro f hf
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i ∈ A
    · rw [ite_eq_left hi, Finset.mem_singleton]
      rw [← (Finset.mem_filter.mp hf).2] at hi
      exact (Finset.mem_filter.mp hi).2.symm
    · rw [ite_eq_right hi]; exact Finset.mem_univ _
  refine (Finset.card_le_card h).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset]
  have h2 : ∀ i, (if i ∈ A then {e i} else Finset.univ : Finset (Fin m)).card =
      if i ∈ A then 1 else m := fun i => by split_ifs <;> simp
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h3 : (Finset.univ.filter fun i => i ∉ A) = Aᶜ := by ext i; simp
  rw [h3, Finset.card_compl, Fintype.card_fin]

/-- Grouping the edges by the entries that they share with a fixed edge. -/
theorem sum_agree_le (e : Fin k → Fin m) (g : Finset (Fin k) → ℝ) (hg : ∀ A, 0 ≤ g A) :
    ∑ f, g (agree e f) ≤ ∑ A, (m : ℝ) ^ (k - A.card) * g A := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun f => agree e f) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.mp hf).2], Finset.sum_const,
    nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hg A)
  exact_mod_cast card_agree_le e A

theorem card_fiber (i : Fin k) (x : Fin m) :
    (Finset.univ.filter fun e : Fin k → Fin m => e i = x).card = m ^ (k - 1) := by
  have h : (Finset.univ.filter fun e : Fin k → Fin m => e i = x) =
      Fintype.piFinset fun l => if l = i then {x} else Finset.univ := by
    ext e
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨-, h⟩ l
      by_cases hl : l = i
      · subst hl; simp [h]
      · simp [hl]
    · intro h
      have := h i
      simpa using this
  rw [h, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl,
    Finset.prod_congr rfl (g := fun _ => m) fun l hl => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hl)]; simp, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

end Count

end SharpLossBarrierAveragingAnyFixedNumberJointly
