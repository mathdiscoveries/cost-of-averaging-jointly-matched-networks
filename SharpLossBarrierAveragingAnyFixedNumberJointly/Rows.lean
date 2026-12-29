/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussHaar
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rows from different blocks are independent

Rows of the frames that lie in different blocks, scaled by `√d` and multiplied by any signs, are
independent and uniform on the sphere of radius `√d`. Sections 1 and 3 of the written proof use this
for disjoint tuples of rows and for the lists in the batches.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

instance isProbabilityMeasure_haarStackLaw (k L c d : ℕ) :
    IsProbabilityMeasure (haarStackLaw k L c d) := by
  have := haar_total_mass d
  unfold haarStackLaw
  infer_instance

/-- A product measure over pairs of indices is an iterated product measure. -/
theorem pi_map_curry {ι κ X : Type} [Fintype ι] [Fintype κ] [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    Measure.map (fun (z : ι × κ → X) i j => z (i, j)) (Measure.pi fun _ : ι × κ => μ) =
      Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ := by
  have h := Measure.infinitePi_map_curry (fun (_ : ι) (_ : κ) => μ)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

/-- One signed scaled row, as a function of all the blocks. -/
def signedRow {k L c d : ℕ} (e : Fin k × Fin L × Fin c) (r : Fin d) (ε : ℝ)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (s : Fin d) : ℝ :=
  ε * (Real.sqrt d * (F e : Matrix (Fin d) (Fin d) ℝ) r s)

section

variable {k L c d : ℕ}

@[fun_prop]
theorem measurable_signedRow (e : Fin k × Fin L × Fin c) (r : Fin d) (ε : ℝ) :
    Measurable (signedRow (d := d) e r ε) :=
  Measurable.of_eval fun s =>
    (((measurable_haar_entry r s).comp (measurable_pi_apply e)).const_mul _).const_mul _

theorem map_signedRow (hd : 1 ≤ d) (e : Fin k × Fin L × Fin c) (r : Fin d) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : Measure.map (signedRow e r ε) (haarStackLaw k L c d) = sphereLaw d := by
  have := haar_total_mass d
  have h1 : Measure.map (fun F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ => F e)
      (haarStackLaw k L c d) = haarOrthogonal d :=
    (measurePreserving_eval (fun _ => haarOrthogonal d) e).map_eq
  have hrow : Measurable fun (U : Matrix.orthogonalGroup (Fin d) ℝ) (s : Fin d) =>
      Real.sqrt d * (U : Matrix (Fin d) (Fin d) ℝ) r s :=
    Measurable.of_eval fun s => (measurable_haar_entry r s).const_mul _
  have h2 : Measure.map (signedRow e r 1) (haarStackLaw k L c d) = sphereLaw d := by
    rw [← haar_row_law hd r, ← h1, Measure.map_map hrow (measurable_pi_apply e)]
    congr 1
    funext F s
    exact one_mul _
  rcases hε with rfl | rfl
  · exact h2
  · conv_rhs => rw [← sphereLaw_neg d, ← h2]
    rw [Measure.map_map measurable_neg (measurable_signedRow e r 1)]
    congr 1
    funext F s
    simp [signedRow]

/-- Rows from different blocks are independent. -/
theorem iIndepFun_signedRow {J : Type} [Fintype J] (e : J → Fin k × Fin L × Fin c)
    (he : Function.Injective e) (r : J → Fin d) (ε : J → ℝ) :
    iIndepFun (fun p => signedRow (e p) (r p) (ε p)) (haarStackLaw k L c d) := by
  have := haar_total_mass d
  have h1 : iIndepFun (fun (x : Fin k × Fin L × Fin c)
      (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) => F x)
      (haarStackLaw k L c d) :=
    iIndepFun_pi (X := fun _ (U : Matrix.orthogonalGroup (Fin d) ℝ) => U)
      fun _ => measurable_id.aemeasurable
  exact (h1.precomp he).comp
    (fun p (U : Matrix.orthogonalGroup (Fin d) ℝ) s =>
      ε p * (Real.sqrt d * (U : Matrix (Fin d) (Fin d) ℝ) (r p) s))
    fun p => Measurable.of_eval fun s => ((measurable_haar_entry (r p) s).const_mul _).const_mul _

/-- The joint law of rows from different blocks, grouped by the first index. -/
theorem map_rows (hd : 1 ≤ d) {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι × κ → Fin k × Fin L × Fin c) (he : Function.Injective e) (r : ι × κ → Fin d)
    (ε : ι × κ → ℝ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) :
    Measure.map (fun F (i : ι) (j : κ) => signedRow (e (i, j)) (r (i, j)) (ε (i, j)) F)
      (haarStackLaw k L c d) = Measure.pi fun _ : ι => Measure.pi fun _ : κ => sphereLaw d := by
  have h1 := (iIndepFun_signedRow e he r ε).map_fun_eq_pi_map
    fun p => (measurable_signedRow _ _ _).aemeasurable
  simp only [map_signedRow hd _ _ (hε _)] at h1
  rw [← pi_map_curry, ← h1, Measure.map_map]
  · rfl
  · exact Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply _
  · exact Measurable.of_eval fun p => measurable_signedRow _ _ _

/-- Functions of the groups are independent. -/
theorem iIndepFun_rows (hd : 1 ≤ d) {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι × κ → Fin k × Fin L × Fin c) (he : Function.Injective e) (r : ι × κ → Fin d)
    (ε : ι × κ → ℝ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) :
    iIndepFun (fun (i : ι) F (j : κ) => signedRow (e (i, j)) (r (i, j)) (ε (i, j)) F)
      (haarStackLaw k L c d) := by
  have hm : ∀ i : ι, Measurable fun F (j : κ) =>
      signedRow (d := d) (e (i, j)) (r (i, j)) (ε (i, j)) F :=
    fun i => Measurable.of_eval fun j => measurable_signedRow _ _ _
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i => (hm i).aemeasurable, map_rows hd e he r ε hε]
  congr
  funext i
  have h := map_rows hd e he r ε hε
  have h2 := congrArg (Measure.map fun z : ι → κ → Fin d → ℝ => z i) h
  rw [Measure.map_map (measurable_pi_apply i) (Measurable.of_eval hm),
    (measurePreserving_eval (fun _ : ι => Measure.pi fun _ : κ => sphereLaw d) i).map_eq] at h2
  exact h2.symm

theorem map_rows_one (hd : 1 ≤ d) {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι × κ → Fin k × Fin L × Fin c) (he : Function.Injective e) (r : ι × κ → Fin d)
    (ε : ι × κ → ℝ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) (i : ι) :
    Measure.map (fun F (j : κ) => signedRow (e (i, j)) (r (i, j)) (ε (i, j)) F)
      (haarStackLaw k L c d) = Measure.pi fun _ : κ => sphereLaw d := by
  have hm : ∀ i : ι, Measurable fun F (j : κ) =>
      signedRow (d := d) (e (i, j)) (r (i, j)) (ε (i, j)) F :=
    fun i => Measurable.of_eval fun j => measurable_signedRow _ _ _
  have h2 := congrArg (Measure.map fun z : ι → κ → Fin d → ℝ => z i) (map_rows hd e he r ε hε)
  rw [Measure.map_map (measurable_pi_apply i) (Measurable.of_eval hm),
    (measurePreserving_eval (fun _ : ι => Measure.pi fun _ : κ => sphereLaw d) i).map_eq] at h2
  exact h2

end

end SharpLossBarrierAveragingAnyFixedNumberJointly
