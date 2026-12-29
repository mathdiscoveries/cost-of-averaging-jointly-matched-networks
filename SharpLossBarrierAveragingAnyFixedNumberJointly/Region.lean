/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Kernel
import SharpLossBarrierAveragingAnyFixedNumberJointly.Outer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The region of joint matrices is compact

The region `gramRegion k d ρ` is compact. This is the remark on compactness in Section 1 of the
written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix Topology
open scoped Matrix.Norms.L2Operator

/-- The region without logarithms: positive semidefinite matrices with lower bounds on the
determinants. Every condition here is closed. -/
theorem mem_gramRegion_iff {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) {ρ : ℝ}
    (S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) :
    S ∈ gramRegion k d ρ ↔ S.PosSemidef ∧ UnitBlocks S ∧ ∀ A : Finset (Fin k), 2 ≤ A.card →
      Real.exp (-(((A.card : ℝ) - 1) * ρ * (2 * d))) ≤ (subGram A S).det := by
  have hd0 : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  constructor
  · rintro ⟨hS, hU, hdet⟩
    refine ⟨hS.posSemidef, hU, fun A hA => ?_⟩
    have hApd : (subGram A S).PosDef := by
      refine hS.submatrix ?_
      rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨a', ha'⟩, s'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    have h1 : -Real.log (subGram A S).det / (2 * d) ≤ (A.card - 1) * ρ := hdet A hA
    rw [div_le_iff₀ hd0] at h1
    rw [← Real.exp_log hApd.det_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  · rintro ⟨hS, hU, hdet⟩
    refine ⟨?_, hU, fun A hA => ?_⟩
    · have h1 := (Real.exp_pos _).trans_le (hdet Finset.univ (by simpa using hk))
      have h2 : (subGram Finset.univ S).det = S.det := by
        let e : {i : Fin k // i ∈ Finset.univ} × Fin d ≃ Fin k × Fin d :=
          (Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i).prodCongr (Equiv.refl _)
        exact Matrix.det_submatrix_equiv_self e S
      rw [h2] at h1
      exact hS.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr h1.ne'.isUnit)
    · have h1 := Real.log_le_log (Real.exp_pos _) (hdet A hA)
      rw [Real.log_exp] at h1
      change -Real.log (subGram A S).det / (2 * d) ≤ _
      rw [div_le_iff₀ hd0]
      linarith

/-- The compactness of the region, from the determinant bounds and the bound on the entries. -/
theorem isCompact_gramRegion {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (ρ : ℝ) :
    IsCompact (gramRegion k d ρ) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin k × Fin d => Set.univ.pi fun _ : Fin k × Fin d =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hent : ∀ u v : Fin k × Fin d,
      Continuous fun S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ => S u v := fun u v =>
    continuous_id.matrix_elem u v
  have hclosed : IsClosed (gramRegion k d ρ) := by
    have h1 : gramRegion k d ρ = {S | S.PosSemidef} ∩ ({S | UnitBlocks S} ∩
        ⋂ A : Finset (Fin k), ⋂ _ : 2 ≤ A.card,
          {S | Real.exp (-(((A.card : ℝ) - 1) * ρ * (2 * d))) ≤ (subGram A S).det}) := by
      ext S
      simp only [mem_gramRegion_iff hk hd, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [h1]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · have h2 : {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ | S.PosSemidef} =
          {S | S.transpose = S} ∩ ⋂ x : Fin k × Fin d → ℝ, {S | 0 ≤ x ⬝ᵥ S *ᵥ x} := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
        rfl
      rw [h2]
      refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_
      exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
    · have h2 : {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ | UnitBlocks S} =
          ⋂ (i : Fin k) (s : Fin d) (t : Fin d),
            {S | S (i, s) (i, t) = (1 : Matrix (Fin d) (Fin d) ℝ) s t} := by
        ext S
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rfl
      rw [h2]
      exact isClosed_iInter fun i => isClosed_iInter fun s => isClosed_iInter fun t =>
        isClosed_eq (hent _ _) continuous_const
    · refine isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_le continuous_const ?_
      exact Continuous.matrix_det (continuous_id.matrix_submatrix _ _)
  refine hbox.of_isClosed_subset hclosed fun S hS => ?_
  refine Set.mem_univ_pi.mpr fun u => Set.mem_univ_pi.mpr fun v => ?_
  exact abs_le.mp (abs_apply_le_one hS.1.posSemidef (fun x =>
    (hS.2.1 x.1 x.2 x.2).trans (Matrix.one_apply_eq _)) u v)

end SharpLossBarrierAveragingAnyFixedNumberJointly
