/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import SharpLossBarrierAveragingAnyFixedNumberJointly.SpectralWeights
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Kernel
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The eigenvalue cost of one layer

For one layer with matrix `K = S / k`, this file orders the eigenvalues of `K`, compares the
eigenvectors with adapted orthonormal bases of the model blocks, and bounds the sum of the
logarithms of the remaining eigenvalues in terms of the `d` leading ones (`leading_eigen_cost`).
Section 5 of the written proof gets this bound from (13), which is not stated here. In
`SpectralLower.lean`, `layer_cost` uses it to bound `-log det S` from below.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix InnerProductSpace

/-- An eigenbasis of a positive definite matrix, split into the `d` leading eigenvectors and the
rest. The fields are the facts that the written proof takes from the ordered spectrum. -/
structure EigenSplit {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (d m : ℕ) where
  /-- the orthonormal eigenvectors -/
  vec : OrthonormalBasis (Fin d ⊕ Fin m) ℝ (EuclideanSpace ℝ ι)
  /-- the leading eigenvalues -/
  top : Fin d → ℝ
  /-- the other eigenvalues -/
  rest : Fin m → ℝ
  top_antitone : Antitone top
  rest_le_top : ∀ i r, rest r ≤ top i
  top_pos : ∀ i, 0 < top i
  rest_pos : ∀ r, 0 < rest r
  apply_vec : ∀ ν, Matrix.toEuclideanLin K (vec ν) = Sum.elim top rest ν • vec ν
  log_det : Real.log K.det = ∑ i, Real.log (top i) + ∑ r, Real.log (rest r)

/-- The spectral theorem for the symmetric matrices of Section 5, with the eigenvalues in
decreasing order. -/
theorem exists_eigenSplit {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosDef) {d m : ℕ} (hcard : Fintype.card ι = d + m) : Nonempty (EigenSplit K d m) := by
  classical
  set σ : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _) with hσ
  set τ : Fin d ⊕ Fin m ≃ Fin (Fintype.card ι) := finSumFinEquiv.trans (finCongr hcard.symm)
    with hτ
  have hval : ∀ a, hK.1.eigenvalues (σ a) = hK.1.eigenvalues₀ a := fun a => by
    simp [IsHermitian.eigenvalues, hσ]
  refine ⟨{
    vec := hK.1.eigenvectorBasis.reindex (τ.trans σ).symm
    top := fun i => hK.1.eigenvalues₀ (τ (Sum.inl i))
    rest := fun r => hK.1.eigenvalues₀ (τ (Sum.inr r))
    top_antitone := fun i j hij => hK.1.eigenvalues₀_antitone ?_
    rest_le_top := fun i r => hK.1.eigenvalues₀_antitone ?_
    top_pos := fun i => ?_
    rest_pos := fun r => ?_
    apply_vec := fun ν => ?_
    log_det := ?_ }⟩
  · rw [Fin.le_def]
    exact hij
  · rw [Fin.le_def]
    simp only [hτ, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    omega
  · rw [← hval]; exact hK.eigenvalues_pos _
  · rw [← hval]; exact hK.eigenvalues_pos _
  · have h := hK.1.mulVec_eigenvectorBasis (σ (τ ν))
    rw [OrthonormalBasis.reindex_apply]
    simp only [Equiv.symm_symm, Equiv.trans_apply]
    rw [toLpLin_apply, h, WithLp.toLp_smul, hval]
    rcases ν with i | r <;> rfl
  · rw [hK.1.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [Real.log_prod fun i _ => (hK.eigenvalues_pos i).ne', ← (τ.trans σ).sum_comp,
      Fintype.sum_sum_type]
    simp only [Equiv.trans_apply, hval]

section Split

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ} {d m : ℕ}

/-- The quadratic form in the eigenbasis, used for every Rayleigh quotient below. -/
theorem EigenSplit.inner_apply_self (e : EigenSplit K d m) (hK : K.IsHermitian)
    (x : EuclideanSpace ℝ ι) : ⟪x, Matrix.toEuclideanLin K x⟫_ℝ =
      ∑ i, ⟪x, e.vec (Sum.inl i)⟫_ℝ ^ 2 * e.top i +
        ∑ r, ⟪x, e.vec (Sum.inr r)⟫_ℝ ^ 2 * e.rest r := by
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hK
  have h : ∀ ν, ⟪x, e.vec ν⟫_ℝ * ⟪e.vec ν, Matrix.toEuclideanLin K x⟫_ℝ =
      ⟪x, e.vec ν⟫_ℝ ^ 2 * Sum.elim e.top e.rest ν := fun ν => by
    rw [← hsym (e.vec ν) x, e.apply_vec, real_inner_smul_left, real_inner_comm x]
    ring
  rw [← e.vec.sum_inner_mul_inner, Fintype.sum_sum_type]
  simp only [h, Sum.elim_inl, Sum.elim_inr]

/-- Parseval in the eigenbasis, in the split form that gives the row sums of the weights. -/
theorem EigenSplit.sum_sq (e : EigenSplit K d m) (x : EuclideanSpace ℝ ι) :
    ∑ i, ⟪x, e.vec (Sum.inl i)⟫_ℝ ^ 2 + ∑ r, ⟪x, e.vec (Sum.inr r)⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  rw [← e.vec.sum_sq_inner_left x, Fintype.sum_sum_type]

end Split

section Blocks

variable {k d : ℕ}

/-- The part of a vector that belongs to model `b`. -/
def blockPart (b : Fin k) (x : EuclideanSpace ℝ (Fin k × Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun t => x (b, t)

/-- The vector that is `y` on model `b` and zero on the other models. -/
def blockEmbed (b : Fin k) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin k × Fin d) :=
  WithLp.toLp 2 fun x => if x.1 = b then y x.2 else 0

/-- Moves the weights of the adapted basis into one model. -/
theorem inner_blockEmbed (b : Fin k) (y : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin k × Fin d)) :
    ⟪blockEmbed b y, x⟫_ℝ = ⟪y, blockPart b x⟫_ℝ := by
  simp only [PiLp.inner_apply, blockEmbed, blockPart, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hc
    simp [hc]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- Splits the length of an eigenvector over the models, for the column sums of the weights. -/
theorem sum_norm_blockPart (x : EuclideanSpace ℝ (Fin k × Fin d)) :
    ∑ b, ‖blockPart b x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, blockPart, Fintype.sum_prod_type]

/-- Used for the row sums of the weights. -/
theorem norm_blockEmbed (b : Fin k) (y : EuclideanSpace ℝ (Fin d)) :
    ‖blockEmbed b y‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_blockEmbed, ← real_inner_self_eq_norm_sq]
  congr 1
  ext t
  simp [blockPart, blockEmbed]

/-- Section 5 uses that the diagonal blocks of `S / k` are `1/k` times the identity. This is that
fact for the quadratic form. -/
theorem inner_apply_blockEmbed {K : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} {c : ℝ}
    (hK : ∀ b s t, K (b, s) (b, t) = c * (1 : Matrix (Fin d) (Fin d) ℝ) s t) (b : Fin k)
    (y : EuclideanSpace ℝ (Fin d)) :
    ⟪blockEmbed b y, Matrix.toEuclideanLin K (blockEmbed b y)⟫_ℝ = c * ‖y‖ ^ 2 := by
  have h : blockPart b (Matrix.toEuclideanLin K (blockEmbed b y)) = c • y := by
    ext t
    simp only [blockPart, toLpLin_apply, blockEmbed, mulVec, dotProduct, Fintype.sum_prod_type,
      PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single b]
    · simp [hK, Matrix.one_apply]
    · intro a _ ha
      simp [ha]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [inner_blockEmbed, h, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- The bound that Section 5 gets from (13), for the matrix `K = S / k`. The bases of the model
blocks come from the Gram-Schmidt process, which gives a triangular table of weights and replaces
the traced subspaces of the written proof. The upper bound on the leading eigenvalues is needed to
place them in the domain of the rate. -/
theorem leading_eigen_cost (hk : 2 ≤ k) {K : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ}
    (hKp : K.PosDef)
    (hK : ∀ b s t, K (b, s) (b, t) = 1 / (k : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) s t) {m : ℕ}
    (e : EigenSplit K d m) :
    (∀ i, e.top i ∈ Set.Ico (1 / (k : ℝ)) 1) ∧
      ∑ r, Real.log (e.rest r) ≤ ((k : ℝ) - 1) * ∑ i, Real.log ((1 - e.top i) / (k - 1)) := by
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Fintype.card (Fin d) := by simp
  set f : Fin k → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := fun b =>
    gramSchmidtOrthonormalBasis hfin fun j => blockPart b (e.vec (Sum.inl j)) with hf
  set g : Fin k → Fin d → EuclideanSpace ℝ (Fin k × Fin d) := fun b i => blockEmbed b (f b i)
    with hg
  set D : Fin d → Fin d → ℝ := fun i j => ∑ b, ⟪g b i, e.vec (Sum.inl j)⟫_ℝ ^ 2 with hD
  set C : Fin d → Fin m → ℝ := fun i r => ∑ b, ⟪g b i, e.vec (Sum.inr r)⟫_ℝ ^ 2 with hC
  have hgn : ∀ b i, ‖g b i‖ ^ 2 = 1 := fun b i => by
    rw [hg]; simp only; rw [norm_blockEmbed, (f b).orthonormal.1 i, one_pow]
  have hD0 : ∀ i j, 0 ≤ D i j := fun i j => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hC0 : ∀ i r, 0 ≤ C i r := fun i j => Finset.sum_nonneg fun b _ => sq_nonneg _
  have htri : ∀ i j, j < i → D i j = 0 := fun i j hij => by
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hg]; simp only
    rw [inner_blockEmbed, hf]; simp only
    rw [gramSchmidtOrthonormalBasis_inv_triangular hfin _ hij, zero_pow two_ne_zero]
  have hsum : ∀ ν, ∑ i, ∑ b, ⟪g b i, e.vec ν⟫_ℝ ^ 2 = 1 := fun ν => by
    rw [Finset.sum_comm]
    simp only [hg, inner_blockEmbed]
    simp only [(f _).sum_sq_inner_right]
    rw [sum_norm_blockPart, e.vec.orthonormal.1 ν, one_pow]
  have hrow : ∀ i, ∑ j, D i j + ∑ r, C i r = k := fun i => by
    rw [hD, hC]; simp only
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin m), ← Finset.sum_add_distrib]
    simp only [e.sum_sq, hgn]
    simp
  have hval : ∀ i, ∑ j, D i j * e.top j + ∑ r, C i r * e.rest r = 1 := fun i => by
    rw [hD, hC]; simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (γ := Fin m), ← Finset.sum_add_distrib]
    simp only [← e.inner_apply_self hKp.1]
    simp only [hg, inner_apply_blockEmbed hK, (f _).orthonormal.1 i]
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_one_div_cancel (by positivity)
  refine ⟨fun i => ⟨leading_ge (by linarith) hD0 hC0 htri hrow hval e.top_antitone e.rest_le_top i,
    leading_lt_one hk1 hC0 htri (fun j => hsum _) hD0 hrow hval e.top_antitone e.top_pos
      e.rest_pos i⟩, ?_⟩
  exact sum_log_rest_le hk1 hD0 hC0 htri (fun j => hsum _) (fun r => hsum _) hrow hval
    e.top_antitone e.rest_le_top e.top_pos e.rest_pos

end Blocks

section Convex

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ} {d m : ℕ} {φ : ℝ → ℝ}

/-- The passage from the leading eigenvectors to any orthonormal vectors, by Jensen. It stands in
for the exterior powers and the prefix sums in Section 6. -/
theorem sum_convex_rayleigh_le (e : EigenSplit K d m) (hK : K.IsHermitian)
    (hφ : ConvexOn ℝ (Set.Iio 1) φ) (hmono : MonotoneOn φ (Set.Iio 1)) (htop : ∀ i, e.top i < 1)
    {p : Fin d → EuclideanSpace ℝ ι} (hp : Orthonormal ℝ p) :
    ∑ a, φ ⟪p a, Matrix.toEuclideanLin K (p a)⟫_ℝ ≤ ∑ i, φ (e.top i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hrest : ∀ r, e.rest r < 1 := fun r => (e.rest_le_top ⟨0, hd⟩ r).trans_lt (htop _)
  have h1 : ∀ a, φ ⟪p a, Matrix.toEuclideanLin K (p a)⟫_ℝ ≤
      ∑ i, ⟪p a, e.vec (Sum.inl i)⟫_ℝ ^ 2 * φ (e.top i) +
        ∑ r, ⟪p a, e.vec (Sum.inr r)⟫_ℝ ^ 2 * φ (e.rest r) := fun a => by
    have h := hφ.map_sum_le (t := Finset.univ) (w := fun ν => ⟪p a, e.vec ν⟫_ℝ ^ 2)
      (p := Sum.elim e.top e.rest) (fun ν _ => sq_nonneg _)
      (by rw [e.vec.sum_sq_inner_left, hp.1 a, one_pow])
      (fun ν _ => by rcases ν with i | r; exacts [htop i, hrest r])
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
      ← e.inner_apply_self hK] using h
  refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (α := Fin m)]
  simp only [← Finset.sum_mul]
  refine sum_weights_le_leading (fun i r => hmono (hrest r) (htop i) (e.rest_le_top i r))
    (fun i => Finset.sum_nonneg fun a _ => sq_nonneg _) (fun i => ?_)
    (fun r => Finset.sum_nonneg fun a _ => sq_nonneg _) ?_
  · have h := hp.sum_inner_products_le (s := Finset.univ) (e.vec (Sum.inl i))
    rw [e.vec.orthonormal.1, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  · rw [Finset.sum_comm, Finset.sum_comm (γ := Fin m), ← Finset.sum_add_distrib]
    simp only [e.sum_sq, hp.1, one_pow]
    simp

/-- The same bound for the diagonal entries between two orthonormal families, which is the form that
the triangular factors in one layer have. -/
theorem sum_convex_pairing_le (e : EigenSplit K d m) (hK : K.PosSemidef)
    (hφ : ConvexOn ℝ (Set.Iio 1) φ) (hmono : MonotoneOn φ (Set.Iio 1)) (htop : ∀ i, e.top i < 1)
    {p q : Fin d → EuclideanSpace ℝ ι} (hp : Orthonormal ℝ p) (hq : Orthonormal ℝ q) :
    (∀ a, ⟪q a, Matrix.toEuclideanLin K (p a)⟫_ℝ < 1) ∧
      ∑ a, φ ⟪q a, Matrix.toEuclideanLin K (p a)⟫_ℝ ≤ ∑ i, φ (e.top i) := by
  have hsym := isSymmetric_toEuclideanLin_iff.mpr hK.1
  have hpos : ∀ x, 0 ≤ ⟪x, Matrix.toEuclideanLin K x⟫_ℝ := fun x => by
    have h := hK.dotProduct_mulVec_nonneg (WithLp.ofLp x)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm] using h
  have hlt : ∀ {p : Fin d → EuclideanSpace ℝ ι}, Orthonormal ℝ p → ∀ a,
      ⟪p a, Matrix.toEuclideanLin K (p a)⟫_ℝ < 1 := fun {p} hp a => by
    have hs := e.sum_sq (p a)
    rw [hp.1 a, one_pow] at hs
    have : Nonempty (Fin d) := ⟨a⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max e.top
    rw [e.inner_apply_self hK.1]
    calc _ ≤ ∑ i, ⟪p a, e.vec (Sum.inl i)⟫_ℝ ^ 2 * e.top i₀ +
          ∑ r, ⟪p a, e.vec (Sum.inr r)⟫_ℝ ^ 2 * e.top i₀ :=
        add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi₀ i) (sq_nonneg _))
          (Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (e.rest_le_top i₀ r) (sq_nonneg _))
      _ = e.top i₀ := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, hs, one_mul]
      _ < 1 := htop i₀
  have hle : ∀ a, ⟪q a, Matrix.toEuclideanLin K (p a)⟫_ℝ ≤
      (1 / 2 : ℝ) • ⟪q a, Matrix.toEuclideanLin K (q a)⟫_ℝ +
        (1 / 2 : ℝ) • ⟪p a, Matrix.toEuclideanLin K (p a)⟫_ℝ := fun a => by
    have h := hpos (q a - p a)
    have h2 : ⟪p a, Matrix.toEuclideanLin K (q a)⟫_ℝ = ⟪q a, Matrix.toEuclideanLin K (p a)⟫_ℝ := by
      rw [← hsym (p a) (q a), real_inner_comm]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h2] at h
    simp only [smul_eq_mul]
    linarith
  have hmid : ∀ a, (1 / 2 : ℝ) • ⟪q a, Matrix.toEuclideanLin K (q a)⟫_ℝ +
      (1 / 2 : ℝ) • ⟪p a, Matrix.toEuclideanLin K (p a)⟫_ℝ < 1 := fun a => by
    have := hlt hp a
    have := hlt hq a
    simp only [smul_eq_mul]
    linarith
  refine ⟨fun a => (hle a).trans_lt (hmid a), ?_⟩
  have h1 := sum_convex_rayleigh_le e hK.1 hφ hmono htop hp
  have h2 := sum_convex_rayleigh_le e hK.1 hφ hmono htop hq
  have h3 : ∀ a, φ ⟪q a, Matrix.toEuclideanLin K (p a)⟫_ℝ ≤
      (1 / 2 : ℝ) * φ ⟪q a, Matrix.toEuclideanLin K (q a)⟫_ℝ +
        (1 / 2 : ℝ) * φ ⟪p a, Matrix.toEuclideanLin K (p a)⟫_ℝ := fun a =>
    (hmono ((hle a).trans_lt (hmid a)) (hmid a) (hle a)).trans
      (hφ.2 (hlt hq a) (hlt hp a) (by norm_num) (by norm_num) (by norm_num))
  refine (Finset.sum_le_sum fun a _ => h3 a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

end Convex

end SharpLossBarrierAveragingAnyFixedNumberJointly
