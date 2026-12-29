/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.NibbleInduct
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounding a fractional matching to random permutations

Every matching extends to a `k`-tuple of permutations of the vertex classes. Extending the
random matching from the nibble gives a random tuple of permutations. The `ℓ¹` distance between
its edge probabilities and the given weights is at most the missing mass `m − ∑ e, w e` plus the
rounding error in `exists_rounding`, where `m` is the size of each class.
This is the rounding step of the written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The unmatched vertices of all classes are equally many, so they can be matched arbitrarily. -/
lemma exists_perm_extend [Finite ι] (hk : 0 < k) {M : Finset (Fin k → ι)} (hM : IsMatching M) :
    ∃ σ : Fin k → Equiv.Perm ι, ∀ e ∈ M, ∃ x, ∀ i, σ i x = e i := by
  classical
  have hbij : ∀ i : Fin k, Function.Bijective
      (fun e : {e // e ∈ M} => (⟨e.1 i, e.1, e.2, rfl⟩ : {y // ∃ e ∈ M, e i = y})) := by
    intro i
    constructor
    · intro e f hef
      by_contra hne
      exact hM e.1 e.2 f.1 f.2 (fun h => hne (Subtype.ext h)) i (congrArg Subtype.val hef)
    · rintro ⟨y, e, he, rfl⟩
      exact ⟨⟨e, he⟩, rfl⟩
  let φ := fun i => Equiv.ofBijective _ (hbij i)
  let i₀ : Fin k := ⟨0, hk⟩
  refine ⟨fun i => ((φ i₀).symm.trans (φ i)).extendSubtype, fun e he => ⟨e i₀, fun i => ?_⟩⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨e, he, rfl⟩, Equiv.trans_apply]
  have h1 : (φ i₀).symm ⟨e i₀, e, he, rfl⟩ = ⟨e, he⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [h1]
  rfl

/-- The edge probabilities of a random tuple of permutations with law `μ`. -/
def permVec (μ : (Fin k → Equiv.Perm ι) → ℝ) (e : Fin k → ι) : ℝ :=
  ∑ σ, if ∃ x, ∀ i, σ i x = e i then μ σ else 0

/-- Extending the random matching only raises edge probabilities. -/
lemma exists_perm_law (hk : 0 < k) {w q : (Fin k → ι) → ℝ} (hq : q ∈ matchHull w) :
    ∃ μ : (Fin k → Equiv.Perm ι) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
      ∀ e, q e ≤ permVec μ e := by
  have hsub : matchHull w ⊆ {q | ∃ μ : (Fin k → Equiv.Perm ι) → ℝ, (∀ σ, 0 ≤ μ σ) ∧
      ∑ σ, μ σ = 1 ∧ ∀ e, q e ≤ permVec μ e} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨M, -, hM, rfl⟩
      obtain ⟨σ, hσ⟩ := exists_perm_extend hk hM
      refine ⟨fun τ => if τ = σ then 1 else 0, fun τ => by dsimp only; split_ifs <;> simp,
        by simp, ?_⟩
      intro e
      have hnn : ∀ τ ∈ (Finset.univ : Finset (Fin k → Equiv.Perm ι)),
          0 ≤ if ∃ x, ∀ i, τ i x = e i then (if τ = σ then (1 : ℝ) else 0) else 0 := by
        intro τ _
        split_ifs <;> simp
      unfold edgeVec permVec
      split_ifs with he
      · have := Finset.single_le_sum hnn (Finset.mem_univ σ)
        simpa [hσ e he] using this
      · exact Finset.sum_nonneg hnn
    · rintro q₁ ⟨μ₁, h1, h1', h1''⟩ q₂ ⟨μ₂, h2, h2', h2''⟩ a b ha hb hab
      refine ⟨fun σ => a * μ₁ σ + b * μ₂ σ, fun σ =>
        add_nonneg (mul_nonneg ha (h1 σ)) (mul_nonneg hb (h2 σ)), ?_, fun e => ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1', h2', mul_one,
          mul_one, hab]
      · have h3 : permVec (fun σ => a * μ₁ σ + b * μ₂ σ) e =
            a * permVec μ₁ e + b * permVec μ₂ e := by
          unfold permVec
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp
        rw [h3]
        exact add_le_add (mul_le_mul_of_nonneg_left (h1'' e) ha)
          (mul_le_mul_of_nonneg_left (h2'' e) hb)
  exact hsub hq

/-- A tuple of permutations always has exactly `card ι` edges, which fixes the total mass. -/
lemma sum_permVec (hk : 0 < k) {μ : (Fin k → Equiv.Perm ι) → ℝ} (hμ : ∑ σ, μ σ = 1) :
    ∑ e, permVec μ e = Fintype.card ι := by
  unfold permVec
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Fin k → Equiv.Perm ι,
      ∑ e : Fin k → ι, (if ∃ x, ∀ i, σ i x = e i then μ σ else 0) = Fintype.card ι * μ σ := by
    intro σ
    have hinj : Function.Injective fun (x : ι) (i : Fin k) => σ i x := fun x y hxy =>
      (σ ⟨0, hk⟩).injective (congrFun hxy ⟨0, hk⟩)
    have h2 : (Finset.univ.filter fun e : Fin k → ι => ∃ x, ∀ i, σ i x = e i) =
        Finset.univ.image fun (x : ι) (i : Fin k) => σ i x := by
      ext e
      simp [funext_iff]
    rw [← Finset.sum_filter, Finset.sum_const, h2, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, ← Finset.mul_sum, hμ, mul_one]

/-- **Rounding.** The `ℓ¹` distance from `w` to the edge marginals of some random complete
matching is at most `m − ∑ e, w e` plus the stated rounding error, where `m` is the class size. -/
theorem exists_rounding (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : (Fin k → ι) → ℝ) (δ η : ℝ) (R : ℕ),
      (∀ e, 0 ≤ w e) → (∀ i x, ∑ e with e i = x, w e ≤ 1) →
      (∀ i l x y, i ≠ l → ∑ e with e i = x ∧ e l = y, w e ≤ δ) →
      0 ≤ δ → 0 < η → η ≤ 1 / 2 → δ * ((1 - η)⁻¹) ^ (k * R) ≤ 1 →
      ∃ μ : (Fin k → Equiv.Perm ι) → ℝ, (∀ σ, 0 ≤ μ σ) ∧ ∑ σ, μ σ = 1 ∧
        ∑ e, |(∑ σ, if ∃ x, ∀ i, σ i x = e i then μ σ else 0) - w e| ≤
          (Fintype.card ι - ∑ e, w e) + C * Fintype.card ι *
            (η + (1 - η) ^ R + Real.sqrt (δ * ((1 - η)⁻¹) ^ (k * R)) / η) := by
  have hc0 := momentConst_nonneg k
  have hk0 : 0 < k := by omega
  set c := (k : ℝ) * (momentConst k + 1) with hc
  have hcnn : 0 ≤ c := by positivity
  refine ⟨2 * (1 + k + c), by positivity, ?_⟩
  intro ι _ _ w δ η R hw hdeg hcod hδ hη hη2 hsmall
  have hp : 0 < 1 - η := by linarith
  set P := δ * ((1 - η)⁻¹) ^ (k * R) with hP
  have hP0 : 0 ≤ P := by positivity
  set r := Real.sqrt P with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hsmall
  have hs0 : 0 < max r (η ^ 2) := lt_max_of_lt_right (by positivity)
  have hs1 : max r (η ^ 2) ≤ 1 := max_le hr1 (by nlinarith)
  have hPs : P ≤ max r (η ^ 2) ^ 2 := by
    rw [← Real.sq_sqrt hP0]
    exact pow_le_pow_left₀ hr0 (le_max_left _ _) 2
  obtain ⟨q, hq, hqd⟩ := exists_cover hk0 hη hη2 hs0 hs1 R w δ hw hdeg hδ hcod hPs
  obtain ⟨μ, hμ0, hμ1, hμq⟩ := exists_perm_law hk0 hq
  refine ⟨μ, hμ0, hμ1, ?_⟩
  change ∑ e, |permVec μ e - w e| ≤ _
  have hW : ∑ e, w e ≤ Fintype.card ι := by
    rw [← sum_star w ⟨0, hk0⟩]
    calc ∑ x, ∑ e ∈ star ⟨0, hk0⟩ x, w e ≤ ∑ _x : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => hdeg _ x
      _ = Fintype.card ι := by simp
  have hW0 : 0 ≤ ∑ e, w e := Finset.sum_nonneg fun e _ => hw e
  have habs : ∀ e, |permVec μ e - w e| ≤ (permVec μ e - w e) + 2 * max (w e - q e) 0 := by
    intro e
    have h1 := hμq e
    have h2 := le_max_left (w e - q e) 0
    have h3 := le_max_right (w e - q e) 0
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsdiv : max r (η ^ 2) / η ≤ r / η + η := by
    rw [div_le_iff₀ hη, add_mul, div_mul_cancel₀ _ hη.ne']
    exact max_le (by nlinarith) (by nlinarith)
  have hrη : 0 ≤ r / η := by positivity
  have hpR : 0 ≤ (1 - η) ^ R := by positivity
  have herr : (1 - η) ^ R + k * η + c * max r (η ^ 2) / η ≤
      (1 + k + c) * (η + (1 - η) ^ R + r / η) := by
    rw [mul_div_assoc]
    have h1 := mul_le_mul_of_nonneg_left hsdiv hcnn
    have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_nonneg hcnn hpR, mul_nonneg hk' hpR, mul_nonneg hk' hrη]
  have hE0 : 0 ≤ (1 + k + c) * (η + (1 - η) ^ R + r / η) := by positivity
  calc ∑ e, |permVec μ e - w e|
      ≤ ∑ e, ((permVec μ e - w e) + 2 * max (w e - q e) 0) :=
        Finset.sum_le_sum fun e _ => habs e
    _ = (Fintype.card ι - ∑ e, w e) + 2 * ∑ e, max (w e - q e) 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_permVec hk0 hμ1, Finset.mul_sum]
    _ ≤ (Fintype.card ι - ∑ e, w e) +
          2 * ((1 + k + c) * (η + (1 - η) ^ R + r / η) * Fintype.card ι) := by
        have := hqd.trans (mul_le_mul herr hW hW0 hE0)
        linarith
    _ = _ := by ring

end SharpLossBarrierAveragingAnyFixedNumberJointly
