/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.BatchPerm
public import SharpLossBarrierAveragingAnyFixedNumberJointly.ListMoments
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Rows
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages over the batches concentrate

For a fixed row position the lists of different batches are independent, so the average over the
batches of a bounded function of the lists is close to its mean. Section 3 of the written proof uses
the same exponential moment argument for the entries of the batch matrices.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

/-- The two-sided exponential bound for averages of independent bounded variables. -/
theorem measure_average_deviation_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Ω → ℝ) (hind : iIndepFun X μ)
    (hmeas : ∀ β, Measurable (X β)) {a b M₀ t : ℝ} (hab : a < b)
    (hX : ∀ β ω, X β ω ∈ Set.Icc a b) (hmean : ∀ β, ∫ ω, X β ω ∂μ = M₀) (ht : 0 ≤ t) :
    μ.real {ω | t < |(∑ β, X β ω) / N - M₀|} ≤ 2 * Real.exp (-(2 * N * t ^ 2 / (b - a) ^ 2)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsub : ∀ β, HasSubgaussianMGF (fun ω => X β ω - M₀) ((‖b - a‖₊ / 2) ^ 2) μ := by
    intro β
    have h := hasSubgaussianMGF_of_mem_Icc (μ := μ) (hmeas β).aemeasurable
      (Filter.Eventually.of_forall (hX β))
    rwa [hmean β] at h
  have hind1 : iIndepFun (fun β ω => X β ω - M₀) μ :=
    hind.comp (fun _ x => x - M₀) fun _ => by fun_prop
  have hind2 : iIndepFun (fun β ω => -(X β ω - M₀)) μ :=
    hind.comp (fun _ x => -(x - M₀)) fun _ => by fun_prop
  have hNt : 0 ≤ N * t := by positivity
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind1 (s := Finset.univ)
    (fun β _ => hsub β) hNt
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind2 (s := Finset.univ)
    (fun β _ => (hsub β).neg) hNt
  have hexp : -(N * t) ^ 2 / (2 * ((∑ _β : Fin N, (‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ)) =
      -(2 * N * t ^ 2 / (b - a) ^ 2) := by
    push_cast
    rw [Real.norm_of_nonneg hba.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [hexp] at h1 h2
  have hcover : {ω | t < |(∑ β, X β ω) / N - M₀|} ⊆
      {ω | N * t ≤ ∑ β, (X β ω - M₀)} ∪ {ω | N * t ≤ ∑ β, -(X β ω - M₀)} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    have h3 : ∑ β, (X β ω - M₀) = N * ((∑ β, X β ω) / N - M₀) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib, h3]
    rcases lt_abs.mp hω with h4 | h4
    · left; exact mul_le_mul_of_nonneg_left h4.le hN0.le
    · right; rw [← mul_neg]; exact mul_le_mul_of_nonneg_left h4.le hN0.le
  refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  linarith

section

variable {k L N m c d : ℕ} (h : N * m ≤ c)

/-- The concentration of the averages over the batches, for one row position. -/
theorem measure_batch_deviation_le (hN : 1 ≤ N) (hd : 1 ≤ d) (j : Fin L) (r : Fin d)
    (Φ : (Fin k → Fin m → Fin d → ℝ) → ℝ) (hΦ : Measurable Φ) {a b t : ℝ} (hab : a < b)
    (hΦb : ∀ y : Fin k → Fin m → Fin d → ℝ, (∀ i x, ∑ s, y i x s ^ 2 = d) → Φ y ∈ Set.Icc a b)
    (ht : 0 ≤ t) :
    (haarStackLaw k L c d).real {F | t < |(∑ β : Fin N, Φ (batchLists h F j (β, r))) / N -
      ∫ y, Φ y ∂sphereLists k m d|} ≤ 2 * Real.exp (-(2 * N * t ^ 2 / (b - a) ^ 2)) := by
  let e : Fin N × (Fin k × Fin m) → Fin k × Fin L × Fin c := fun p =>
    (p.2.1, j, batchBlock h (p.1, p.2.2))
  have he : Function.Injective e := by
    rintro ⟨β, i, x⟩ ⟨β', i', x'⟩ hp
    simp only [e, Prod.mk.injEq] at hp
    have h1 := batchBlock_injective h hp.2.2
    simp only [Prod.mk.injEq] at h1
    rw [hp.1, h1.1, h1.2]
  have hind := iIndepFun_rows hd e he (fun _ => r) (fun _ => 1) fun _ => Or.inl rfl
  have hmap := map_rows_one hd e he (fun _ => r) (fun _ => 1) fun _ => Or.inl rfl
  let cur : (Fin k × Fin m → Fin d → ℝ) → Fin k → Fin m → Fin d → ℝ := fun z i x => z (i, x)
  have hcur : Measurable cur := Measurable.of_eval fun i => Measurable.of_eval fun x =>
    measurable_pi_apply _
  have hrow : ∀ β, Measurable fun (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
      (q : Fin k × Fin m) => signedRow (e (β, q)) r 1 F := fun β =>
    Measurable.of_eval fun q => measurable_signedRow _ _ _
  have hlists : ∀ β (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ),
      batchLists h F j (β, r) = cur fun q => signedRow (e (β, q)) r 1 F := by
    intro β F
    funext i x s
    simp only [cur, signedRow, one_mul]
    rfl
  refine measure_average_deviation_le hN (fun β F => Φ (batchLists h F j (β, r))) ?_ ?_ hab
    (fun β F => hΦb _ (batchLists_norm h F j (β, r))) ?_ ht
  · simp only [hlists]
    exact hind.comp (fun _ z => Φ (cur z)) fun _ => hΦ.comp hcur
  · intro β
    simp only [hlists]
    exact (hΦ.comp hcur).comp (hrow β)
  · intro β
    simp only [hlists]
    have h2 : Measure.map cur (Measure.pi fun _ : Fin k × Fin m => sphereLaw d) =
        sphereLists k m d := pi_map_curry (sphereLaw d)
    rw [← h2, integral_map hcur.aemeasurable hΦ.aestronglyMeasurable, ← hmap β]
    exact (integral_map (hrow β).aemeasurable (hΦ.comp hcur).aestronglyMeasurable).symm

end

end SharpLossBarrierAveragingAnyFixedNumberJointly
