/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Objects used only in the proofs

The deterministic loss `f_p(S_1, …, S_L)` of Section 4 of the written proof, the Gaussian score
`ℓ_T` of Section 1, and the law of one scaled row of a Haar orthogonal matrix.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory

/-! ## The deterministic loss -/

/-- The block column `A = w ⊗ I_d`, whose block of model `i` is `w_i I`. -/
def blockColumn {κ : Type} {d : ℕ} (w : κ → ℝ) : Matrix (κ × Fin d) (Fin d) ℝ :=
  Matrix.of fun x t => if x.2 = t then w x.1 else 0

/-- The matrix `D_w S D_w`, where `D_w` multiplies the block of model `i` by `w_i`. In the written
proof this is `K_p(S)` when `w_i = √p_i`. -/
def scaleGram {κ : Type} {d : ℕ} (w : κ → ℝ) (S : Matrix (κ × Fin d) (κ × Fin d) ℝ) :
    Matrix (κ × Fin d) (κ × Fin d) ℝ :=
  Matrix.of fun x y => w x.1 * S x y * w y.1

/-- The product `K_m ⋯ K_1 B`. The factors are indexed from `0` in Lean. -/
def gramChain {κ ι : Type} [Fintype κ] (B : Matrix κ ι ℝ) :
    (m : ℕ) → (Fin m → Matrix κ κ ℝ) → Matrix κ ι ℝ
  | 0, _ => B
  | m + 1, K => K (Fin.last m) * gramChain B m (fun j => K j.castSucc)

/-- The matrix `M = Aᵀ K_L ⋯ K_1 A` for the layer matrices `S_1, …, S_L` and the vector `w`. -/
def meanMap {κ : Type} [Fintype κ] {L d : ℕ} (S : Fin L → Matrix (κ × Fin d) (κ × Fin d) ℝ)
    (w : κ → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (blockColumn w).transpose * gramChain (blockColumn w) L fun j => scaleGram w (S j)

/-- The deterministic loss `f = ‖I - M‖_F² / d`. In the written proof this is `f_p` when
`w_i = √p_i`. -/
def meanLoss {κ : Type} [Fintype κ] {L d : ℕ} (S : Fin L → Matrix (κ × Fin d) (κ × Fin d) ℝ)
    (w : κ → ℝ) : ℝ :=
  frobSq (1 - meanMap S w) / d

/-- The diagonal blocks of `S` are the identity. -/
def UnitBlocks {κ : Type} {d : ℕ} (S : Matrix (κ × Fin d) (κ × Fin d) ℝ) : Prop :=
  ∀ (i : κ) (s t : Fin d), S (i, s) (i, t) = (1 : Matrix (Fin d) (Fin d) ℝ) s t

/-- The principal submatrix `S_A` on the blocks in `A`. -/
def subGram {κ : Type} {d : ℕ} (A : Finset κ) (S : Matrix (κ × Fin d) (κ × Fin d) ℝ) :
    Matrix ({i // i ∈ A} × Fin d) ({i // i ∈ A} × Fin d) ℝ :=
  S.submatrix (fun x => ((x.1 : κ), x.2)) (fun x => ((x.1 : κ), x.2))

/-! ## The Gaussian score and the law of a row -/

/-- The log likelihood `ℓ_T(z) = -log det T / 2 + zᵀ (I - T⁻¹) z / 2` of the normal law with
covariance `T` relative to independent standard normals, for `T` positive definite. -/
def score {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (T : Matrix (κ × Fin d) (κ × Fin d) ℝ)
    (z : κ → Fin d → ℝ) : ℝ :=
  -Real.log T.det / 2 +
    (∑ u : κ × Fin d, ∑ v : κ × Fin d, z u.1 u.2 * (1 - T⁻¹) u v * z v.1 v.2) / 2

/-- The law of `d` independent standard normal coordinates. -/
def normalLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => ProbabilityTheory.gaussianReal 0 1

/-- The radial projection of `ℝ^d` to the sphere of radius `√d`. It sends `0` to `0`. -/
def toSphere {d : ℕ} (g : Fin d → ℝ) : Fin d → ℝ :=
  fun s => Real.sqrt d / Real.sqrt (∑ t, g t ^ 2) * g s

/-- The uniform law on the sphere of radius `√d` in `ℝ^d`, for `d ≥ 1`, as the law of a normalized
standard normal vector. -/
def sphereLaw (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.map toSphere (normalLaw d)

end SharpLossBarrierAveragingAnyFixedNumberJointly
