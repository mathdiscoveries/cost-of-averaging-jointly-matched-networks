/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Masks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The networks being averaged

The product of the masked weights of a network built from frames is a chain of random Gram matrices.
For the relabeled stacks, the relations `XᵀX = cI` and unit row norms give loss `d (1 - g)`, as stated
for the simplex vertices in Section 4 of the written proof.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Matrix

/-! ## Relabeling matrices -/

section Labels

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Used to compute rows of relabeled frames: each of them is a row of the frame up to sign. -/
theorem labelMatrices_row {cls : LabelClass} {P : Matrix n n ℝ} (hP : P ∈ labelMatrices cls)
    (x : n) : ∃ (y : n) (e : ℝ), e ^ 2 = 1 ∧ ∀ z, P x z = if z = y then e else 0 := by
  cases cls with
  | ordinary =>
    obtain ⟨σ, rfl⟩ := hP
    refine ⟨σ x, 1, one_pow 2, fun z => ?_⟩
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  | signed =>
    obtain ⟨hrow, -, hval⟩ := hP
    obtain ⟨y, hy, huniq⟩ := hrow x
    refine ⟨y, P x y, ?_, fun z => ?_⟩
    · rcases hval x y with h | h | h
      · exact absurd h hy
      · rw [h]; norm_num
      · rw [h]; norm_num
    · by_cases hz : z = y
      · rw [hz]; simp
      · rw [ite_eq_right hz]
        by_contra h0
        exact hz (huniq z h0)

theorem labelMatrices_transpose_mul {cls : LabelClass} {P : Matrix n n ℝ}
    (hP : P ∈ labelMatrices cls) : P.transpose * P = 1 := by
  cases cls with
  | ordinary =>
    obtain ⟨σ, rfl⟩ := hP
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  | signed =>
    obtain ⟨hrow, hcol, hval⟩ := hP
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hyz : y = z
    · subst hyz
      rw [ite_eq_left rfl]
      obtain ⟨x, hx, huniq⟩ := hcol y
      rw [Finset.sum_eq_single x]
      · rw [Matrix.transpose_apply]
        rcases hval x y with h | h | h
        · exact absurd h hx
        · rw [h]; norm_num
        · rw [h]; norm_num
      · intro w _ hw
        have : P w y = 0 := by
          by_contra h0
          exact hw (huniq w h0)
        rw [Matrix.transpose_apply, this, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ x) h
    · rw [ite_eq_right hyz]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Matrix.transpose_apply]
      by_contra h0
      obtain ⟨w, -, huniq⟩ := hrow x
      have h1 := huniq y (left_ne_zero_of_mul h0)
      have h2 := huniq z (right_ne_zero_of_mul h0)
      exact hyz (h1.trans h2.symm)

theorem one_mem_labelMatrices (cls : LabelClass) : (1 : Matrix n n ℝ) ∈ labelMatrices cls := by
  cases cls with
  | ordinary => exact ⟨1, by simp⟩
  | signed =>
    refine ⟨fun x => ⟨x, by simp, fun y hy => ?_⟩, fun y => ⟨y, by simp, fun x hx => ?_⟩,
      fun x y => ?_⟩
    · by_contra h
      exact hy (Matrix.one_apply_ne (Ne.symm h))
    · by_contra h
      exact hx (Matrix.one_apply_ne h)
    · by_cases h : x = y
      · right; left; rw [h, Matrix.one_apply_eq]
      · left; exact Matrix.one_apply_ne h

end Labels

section Frames

variable {k L c d : ℕ}

theorem frame_transpose_mul (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin k) (j : Fin L) : (frame F i j).transpose * frame F i j = (c : ℝ) • 1 := by
  ext s t
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h : ∀ b : Fin c, ∑ r : Fin d, (frame F i j).transpose s (b, r) * frame F i j (b, r) t =
      (1 : Matrix (Fin d) (Fin d) ℝ) s t := by
    intro b
    have h1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (F (i, j, b)).2
    rw [← h1, Matrix.mul_apply]
    rfl
  rw [Finset.sum_congr rfl fun b _ => h b]
  simp

theorem frame_row (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin k) (j : Fin L) (x : Fin c × Fin d) : ∑ s, frame F i j x s ^ 2 = 1 := by
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (F (i, j, x.1)).2
  have h2 := congrFun (congrFun h1 x.2) x.2
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun s _ => by rw [sq]; rfl

variable {cls : LabelClass} {P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ}

theorem relabeledFrames_transpose_mul
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (hP : IsLabeling cls P)
    (i : Fin k) (j : Fin L) :
    (relabeledFrames F P i j).transpose * relabeledFrames F P i j = (c : ℝ) • 1 := by
  rw [relabeledFrames, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P i j).transpose,
    labelMatrices_transpose_mul (hP.1 i j), Matrix.one_mul, frame_transpose_mul]

theorem relabeledFrames_row
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (hP : IsLabeling cls P)
    (i : Fin k) (j : Fin L) (x : Fin c × Fin d) : ∑ s, relabeledFrames F P i j x s ^ 2 = 1 := by
  obtain ⟨y, e, he, hy⟩ := labelMatrices_row (hP.1 i j) x
  have h : ∀ s, relabeledFrames F P i j x s = e * frame F i j y s := by
    intro s
    rw [relabeledFrames, Matrix.mul_apply]
    simp [hy]
  simp only [h, mul_pow, he, one_mul]
  exact frame_row F i j y

end Frames

/-! ## The masked map as a chain of Gram matrices -/

section Chain

variable {n κ ι : Type} [Fintype n] [DecidableEq n] [Fintype κ]

/-- The product `Z_m ⋯ Z_1 B`, where `Z_j = X_jᵀ D_j X_j / c` as in Section 4 of the written
proof. The factors are indexed from `0` in Lean. -/
def chain (c : ℝ) (B : Matrix κ ι ℝ) :
    (m : ℕ) → (Fin m → Matrix n κ ℝ) → (Fin m → n → ℝ) → Matrix κ ι ℝ
  | 0, _, _ => B
  | m + 1, X, D => c⁻¹ • ((X (Fin.last m)).transpose * (Matrix.diagonal (D (Fin.last m)) *
      (X (Fin.last m) * chain c B m (fun i => X i.castSucc) (fun i => D i.castSucc))))

theorem hiddenMap_frameWeights {L d : ℕ} (hL : 2 ≤ L) (c : ℕ) (g : ℝ)
    (H : Fin L → Matrix n (Fin d) ℝ) (D : Fin L → n → ℝ) (j : ℕ) (hj : j < L) :
    hiddenMap (frameWeights hL c g H) D j hj = Matrix.diagonal (D ⟨j, hj⟩) * (H ⟨j, hj⟩ *
      chain (c : ℝ) 1 j (fun i => H (i.castLE hj.le)) (fun i => D (i.castLE hj.le))) := by
  induction j with
  | zero =>
    rw [hiddenMap, chain, Matrix.mul_one]
    rfl
  | succ j ih =>
    rw [hiddenMap, ih (Nat.lt_of_succ_lt hj), chain]
    simp only [frameWeights, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rfl

theorem maskedMap_frameWeights {L d : ℕ} (hL : 2 ≤ L) (c : ℕ) (g : ℝ)
    (H : Fin L → Matrix n (Fin d) ℝ) (D : Fin L → n → ℝ) :
    maskedMap hL (frameWeights hL c g H) D = g • chain (c : ℝ) 1 L H D := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  rw [maskedMap, hiddenMap_frameWeights, chain]
  simp only [frameWeights, Matrix.smul_mul, div_eq_mul_inv, mul_smul]
  rfl

theorem chain_step_apply (c : ℝ) (X : Matrix n κ ℝ) (Y : Matrix κ ι ℝ) (x : n → ℝ) (s : κ) (t : ι) :
    (c⁻¹ • (X.transpose * (Matrix.diagonal x * (X * Y)))) s t =
      ∑ l, x l * (c⁻¹ * (X l s * (X * Y) l t)) := by
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply, Matrix.diagonal_mul]
  ring

omit [DecidableEq n] in
/-- The sum of the weights in `chain_step_apply`, which is the mean `K_j Y` in the written proof. -/
theorem chain_step_mean [DecidableEq κ] {c : ℝ} (hc : c ≠ 0) (X : Matrix n κ ℝ)
    (hX : X.transpose * X = c • 1) (Y : Matrix κ ι ℝ) (s : κ) (t : ι) :
    ∑ l, c⁻¹ * (X l s * (X * Y) l t) = Y s t := by
  have h : (X.transpose * (X * Y)) s t = c * Y s t := by
    rw [← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  rw [Matrix.mul_apply] at h
  simp only [Matrix.transpose_apply] at h
  rw [h, inv_mul_cancel_left₀ hc]

variable [Fintype ι]

omit [DecidableEq n] in
theorem frobSq_mul_of_isometry [DecidableEq κ] {c : ℝ} (X : Matrix n κ ℝ)
    (hX : X.transpose * X = c • 1) (Y : Matrix κ ι ℝ) : frobSq (X * Y) = c * frobSq Y := by
  have h : ∀ {m : Type} [Fintype m] (Z : Matrix m ι ℝ),
      frobSq Z = ∑ t, (Z.transpose * Z) t t := by
    intro m _ Z
    rw [frobSq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
  rw [h, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.transpose, hX, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

/-- One layer of the variance bound for `XᵀX = cI` and unit rows. -/
theorem integral_frobSq_step [DecidableEq κ] {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (X : Matrix n κ ℝ)
    (hX : X.transpose * X = c • 1) (hrow : ∀ l, ∑ s, X l s ^ 2 = 1) (Y : Matrix κ ι ℝ) :
    ∫ x : n → ℝ, frobSq (c⁻¹ • (X.transpose * (Matrix.diagonal x * (X * Y))))
      ∂(Measure.pi fun _ : n => maskLaw a) = (1 + a / c) * frobSq Y := by
  simp only [frobSq, chain_step_apply]
  rw [integral_finsetSum _ fun s _ => integrable_layerLaw ha _]
  have h : ∀ s, ∫ x : n → ℝ, ∑ t, (∑ l, x l * (c⁻¹ * (X l s * (X * Y) l t))) ^ 2
      ∂(Measure.pi fun _ : n => maskLaw a) =
      ∑ t, Y s t ^ 2 + a * (c⁻¹ ^ 2 * ∑ l, X l s ^ 2 * ∑ t, (X * Y) l t ^ 2) := by
    intro s
    rw [integral_finsetSum _ fun t _ => integrable_layerLaw ha _]
    simp only [integral_mask_sum_sq ha, chain_step_mean hc X hX, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => by ring
  simp only [h, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ s, ∑ l, X l s ^ 2 * ∑ t, (X * Y) l t ^ 2 = c * ∑ s, ∑ t, Y s t ^ 2 := by
    rw [Finset.sum_comm]
    have h3 := frobSq_mul_of_isometry X hX Y
    simp only [frobSq] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, hrow l, one_mul]
  rw [h2]
  field_simp

omit [DecidableEq n] in
/-- Independence of the layers: the last mask can be averaged first. -/
theorem integral_masks_succ {m : ℕ} {a : ℝ} (ha : 0 < a) (φ : (n → ℝ) → (Fin m → n → ℝ) → ℝ) :
    ∫ D : Fin (m + 1) → n → ℝ, φ (D (Fin.last m)) (fun i => D i.castSucc)
      ∂(Measure.pi fun _ : Fin (m + 1) => Measure.pi fun _ : n => maskLaw a) =
    ∫ D : Fin m → n → ℝ, ∫ x : n → ℝ, φ x D ∂(Measure.pi fun _ : n => maskLaw a)
      ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) := by
  have := isProbabilityMeasure_maskLaw ha
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (m + 1) => Measure.pi fun _ : n => maskLaw a) (Fin.last m)
  have h1 := hmp.integral_comp' (fun q : (n → ℝ) × (Fin m → n → ℝ) => φ q.1 q.2)
  have hint : Integrable (fun q : (n → ℝ) × (Fin m → n → ℝ) => φ q.1 q.2)
      ((Measure.pi fun _ : n => maskLaw a).prod
        (Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a)) := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    exact integrable_masks ha _
  have h2 : ∀ D : Fin (m + 1) → n → ℝ,
      φ (D (Fin.last m)) (fun i => D i.castSucc) = (fun q : (n → ℝ) × (Fin m → n → ℝ) => φ q.1 q.2)
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => n → ℝ) (Fin.last m) D) := by
    intro D
    simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    congr 1
    funext i
    change D i.castSucc = D ((Fin.last m).succAbove i)
    rw [Fin.succAbove_last]
  simp only [h2]
  rw [h1, integral_prod_symm _ hint]

omit [Fintype ι] in
/-- The mean of the chain: the centered factors average out layer by layer. -/
theorem integral_chain_apply [DecidableEq κ] {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0) (B : Matrix κ ι ℝ)
    (m : ℕ) (X : Fin m → Matrix n κ ℝ) (hX : ∀ j, (X j).transpose * X j = c • 1) (s : κ) (t : ι) :
    ∫ D, chain c B m X D s t ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) =
      B s t := by
  have := isProbabilityMeasure_maskLaw ha
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    simp only [chain]
    rw [integral_masks_succ ha (fun x D => (c⁻¹ • ((X (Fin.last m)).transpose * (Matrix.diagonal x *
      (X (Fin.last m) * chain c B m (fun i => X i.castSucc) D)))) s t)]
    simp only [chain_step_apply, integral_mask_sum ha, chain_step_mean hc _ (hX _)]
    exact ih (fun i => X i.castSucc) fun j => hX _

/-- The second moment of the chain: every layer contributes the factor `1 + a/c`. -/
theorem integral_frobSq_chain [DecidableEq κ] {a c : ℝ} (ha : 0 < a) (hc : c ≠ 0)
    (B : Matrix κ ι ℝ) (m : ℕ) (X : Fin m → Matrix n κ ℝ)
    (hX : ∀ j, (X j).transpose * X j = c • 1) (hrow : ∀ j l, ∑ s, X j l s ^ 2 = 1) :
    ∫ D, frobSq (chain c B m X D) ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : n => maskLaw a) =
      (1 + a / c) ^ m * frobSq B := by
  have := isProbabilityMeasure_maskLaw ha
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    simp only [chain]
    rw [integral_masks_succ ha (fun x D => frobSq (c⁻¹ • ((X (Fin.last m)).transpose *
      (Matrix.diagonal x * (X (Fin.last m) * chain c B m (fun i => X i.castSucc) D)))))]
    simp only [integral_frobSq_step ha hc _ (hX _) (hrow _)]
    rw [integral_const_mul, ih (fun i => X i.castSucc) (fun j => hX _) fun j => hrow _, pow_succ]
    ring

omit [Fintype ι] in
theorem chain_ones [DecidableEq κ] {c : ℝ} (hc : c ≠ 0) (B : Matrix κ ι ℝ) (m : ℕ)
    (X : Fin m → Matrix n κ ℝ) (hX : ∀ j, (X j).transpose * X j = c • 1) :
    chain c B m X (fun _ _ => 1) = B := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [chain, ih (fun i => X i.castSucc) fun j => hX _, Matrix.diagonal_one, Matrix.one_mul,
      ← Matrix.mul_assoc, hX, Matrix.smul_mul, Matrix.one_mul, inv_smul_smul₀ hc]

end Chain

/-! ## The loss of a vertex network -/

theorem frobSq_smul_sub_one {d : ℕ} (g : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    frobSq (g • Q - 1) = g ^ 2 * frobSq Q - 2 * g * ∑ i, Q i i + d := by
  have h : ∀ i j, (g • Q - 1) i j ^ 2 =
      g ^ 2 * Q i j ^ 2 - (if i = j then 2 * g * Q i j else 0) + if i = j then 1 else 0 := by
    intro i j
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> ring
  simp only [frobSq, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  simp

theorem frobSq_one (d : ℕ) : frobSq (1 : Matrix (Fin d) (Fin d) ℝ) = d := by
  simp [frobSq, Matrix.one_apply, ite_pow]

theorem averageWeights_single {k L d : ℕ} {n : Type} (W : Fin k → Weights L d n) (i : Fin k) :
    averageWeights (Pi.single i 1) W = W i := by
  have h : ∀ {m m' : Type} (M : Fin k → Matrix m m' ℝ),
      ∑ l, (Pi.single i 1 : Fin k → ℝ) l • M l = M i := by
    intro m m' M
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp only [averageWeights, h]

/-- **The networks being averaged.** Let `L ≥ 2`, `a > 0` and `c ≥ 1`. For every choice of frames,
every labeling `P` of either class and every model `i`, the product of the weight matrices of the
relabeled network `W(H^i)` is `g I`, and its dropout loss is `d (1 - g)`. If `d ≥ 1`, then
`E(P, p) = 0` when `p` is the vertex of the simplex that belongs to model `i`. -/
theorem vertex_networks {k L c d : ℕ} (hL : 2 ≤ L) (a : ℝ) (ha : 0 < a) (hc : 1 ≤ c)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (cls : LabelClass)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) (hP : IsLabeling cls P)
    (i : Fin k) :
    maskedMap hL (frameWeights hL c (outputScale a c L) (relabeledFrames F P i)) (fun _ _ => 1) =
      outputScale a c L • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    risk hL a (frameWeights hL c (outputScale a c L) (relabeledFrames F P i)) =
      d * (1 - outputScale a c L) ∧
    (1 ≤ d → excess hL a F P (Pi.single i 1) = 0) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hX := relabeledFrames_transpose_mul F hP i
  have hrow := relabeledFrames_row F hP i
  have hrisk : risk hL a (frameWeights hL c (outputScale a c L) (relabeledFrames F P i)) =
      d * (1 - outputScale a c L) := by
    have := isProbabilityMeasure_maskLaw ha
    set g := outputScale a c L with hg
    have hgpow : g * (1 + a / c) ^ L = 1 := by
      rw [hg, outputScale, ← mul_pow]
      have : (c : ℝ) / (c + a) * (1 + a / c) = 1 := by field_simp
      rw [this, one_pow]
    simp only [risk, maskedMap_frameWeights, frobSq_smul_sub_one]
    rw [integral_add (integrable_masks ha _) (integrable_masks ha _),
      integral_sub (integrable_masks ha _) (integrable_masks ha _), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun s _ => integrable_masks ha _,
      integral_frobSq_chain ha hc0.ne' _ _ _ hX hrow, frobSq_one]
    simp only [integral_chain_apply ha hc0.ne' _ _ _ hX, Matrix.one_apply_eq, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    linear_combination (g * d) * hgpow
  refine ⟨?_, hrisk, fun hd => ?_⟩
  · rw [maskedMap_frameWeights, chain_ones hc0.ne' _ _ _ hX]
  · rw [excess, averageWeights_single, hrisk, sub_self, zero_div]

end SharpLossBarrierAveragingAnyFixedNumberJointly
