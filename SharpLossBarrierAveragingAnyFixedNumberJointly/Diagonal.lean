/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Kernel
public import SharpLossBarrierAveragingAnyFixedNumberJointly.Rate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The diagonal construction

Section 6 attains the value with Gram matrices whose off-diagonal blocks are all equal to one
diagonal matrix. This file builds them, checks the rate bound of every group of models, and bounds
the loss of every weighted average, not only of the uniform one.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix

/-- The matrix with ones on the diagonal and `q` elsewhere. -/
def equiMatrix (κ : Type) [DecidableEq κ] (q : ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i l => if i = l then 1 else q

/-- The Gram matrix of Section 6: any two different models have correlation `q s` in coordinate `s`,
and different coordinates are uncorrelated. -/
def diagGram (κ : Type) [DecidableEq κ] {d : ℕ} (q : Fin d → ℝ) :
    Matrix (κ × Fin d) (κ × Fin d) ℝ :=
  Matrix.blockDiagonal fun s => equiMatrix κ (q s)

section Gram

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- The determinant that turns into the rate in Section 6. -/
theorem det_equiMatrix {q : ℝ} (hq : q < 1) {n : ℕ} (hn : Fintype.card κ = n + 1) :
    (equiMatrix κ q).det = (1 - q) ^ n * (1 + n * q) := by
  have h0 : 1 - q ≠ 0 := by linarith
  have h : equiMatrix κ q = (1 - q) • (1 + Matrix.replicateCol Unit (fun _ : κ => q / (1 - q)) *
      Matrix.replicateRow Unit fun _ : κ => (1 : ℝ)) := by
    ext i l
    simp only [equiMatrix, of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.mul_apply, replicateCol_apply, replicateRow_apply, smul_eq_mul]
    split_ifs
    · simp; field_simp; ring
    · simp; field_simp
  rw [h, det_smul, det_one_add_replicateCol_mul_replicateRow, hn]
  simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
  push_cast
  field_simp
  ring

/-- Needed for membership in the region of Gram matrices. -/
theorem posDef_diagGram {q : Fin d → ℝ} (h0 : ∀ s, 0 ≤ q s) (h1 : ∀ s, q s < 1) :
    (diagGram κ q).PosDef := by
  have h : diagGram κ q = Matrix.diagonal (fun x : κ × Fin d => 1 - q x.2) +
      (Matrix.of fun (s : Fin d) (x : κ × Fin d) => if s = x.2 then Real.sqrt (q s) else 0)ᴴ *
        (Matrix.of fun (s : Fin d) (x : κ × Fin d) => if s = x.2 then Real.sqrt (q s) else 0) := by
    ext ⟨i, s⟩ ⟨l, t⟩
    simp only [diagGram, blockDiagonal_apply, equiMatrix, of_apply, Matrix.add_apply,
      diagonal_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial, Prod.mk.injEq]
    rcases eq_or_ne s t with rfl | hst
    · rcases eq_or_ne i l with rfl | hil
      · simp [Real.mul_self_sqrt (h0 s)]
      · simp [hil, Real.mul_self_sqrt (h0 s)]
    · simp [hst, hst.symm]
  rw [h]
  exact (PosDef.diagonal fun x => by linarith [h1 x.2]).add_posSemidef
    (posSemidef_conjTranspose_mul_self _)

end Gram

section Cost

variable {k : ℕ}

/-- The rate in terms of the correlation. -/
theorem rate_corr (hk : 2 ≤ k) (q : ℝ) :
    2 * ((k : ℝ) - 1) * rate k ((1 + (k - 1) * q) / k) =
      -(Real.log (1 + (k - 1) * q) + (k - 1) * Real.log (1 - q)) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have e1 : (k : ℝ) * ((1 + (k - 1) * q) / k) = 1 + (k - 1) * q := by field_simp
  have e2 : (k : ℝ) * (1 - (1 + (k - 1) * q) / k) / (k - 1) = 1 - q := by field_simp; ring
  rw [rate, e1, e2]
  field_simp

/-- The comparison of Section 6 that reduces every group of models to the group of all `k`, by
concavity of the logarithm. -/
theorem log_group_le (hk : 2 ≤ k) {q : ℝ} (h0 : 0 ≤ q) {n : ℕ} (hn : n + 1 ≤ k) :
    n * Real.log (1 + (k - 1) * q) ≤ (k - 1) * Real.log (1 + n * q) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hnk : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn
  have hm : (0 : ℝ) ≤ (k - 1) * q := by positivity
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + (k - 1) * q))
    (sub_nonneg.mpr ((div_le_one hk1).mpr (by linarith : (n : ℝ) ≤ k - 1)))
    (div_nonneg n.cast_nonneg hk1.le) (sub_add_cancel 1 _)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have e : (1 - (n : ℝ) / (k - 1)) * 1 + n / (k - 1) * (1 + (k - 1) * q) = 1 + n * q := by
    field_simp; ring
  rw [e, div_mul_eq_mul_div, div_le_iff₀ hk1] at h
  linarith

end Cost

section Mean

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

/-- One coordinate of the chain of averaged maps, one entry for each model. -/
def corrChain (p : κ → ℝ) (q : ℝ) : ℕ → κ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun i => q * ∑ l, p l * corrChain p q n l + (1 - q) * (p i * corrChain p q n i)

/-- Reduces the chain in Section 6 to numbers. -/
theorem gramChain_diagGram {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (q : Fin d → ℝ) (L : ℕ) (i : κ)
    (s t : Fin d) :
    gramChain (blockColumn fun i => Real.sqrt (p i)) L
        (fun _ => scaleGram (fun i => Real.sqrt (p i)) (diagGram κ q)) (i, s) t =
      if s = t then Real.sqrt (p i) * corrChain p (q s) L i else 0 := by
  induction L generalizing i s with
  | zero => simp [gramChain, blockColumn, corrChain]
  | succ L ih =>
    have hstep : gramChain (blockColumn fun i => Real.sqrt (p i)) (L + 1)
        (fun _ => scaleGram (fun i => Real.sqrt (p i)) (diagGram κ q)) (i, s) t =
        ∑ l, ∑ a, scaleGram (fun i => Real.sqrt (p i)) (diagGram κ q) (i, s) (l, a) *
          if a = t then Real.sqrt (p l) * corrChain p (q a) L l else 0 := by
      rw [gramChain, Matrix.mul_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by rw [ih]
    rw [hstep]
    simp only [scaleGram, of_apply, diagGram, blockDiagonal_apply, equiMatrix]
    rcases eq_or_ne s t with rfl | hst
    · simp only [mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, corrChain]
      have h1 : ∀ l, (if i = l then Real.sqrt (p i) * 1 * Real.sqrt (p l) *
            (Real.sqrt (p l) * corrChain p (q s) L l)
          else Real.sqrt (p i) * q s * Real.sqrt (p l) *
            (Real.sqrt (p l) * corrChain p (q s) L l)) =
          Real.sqrt (p i) * (q s * (p l * corrChain p (q s) L l)) +
            if i = l then Real.sqrt (p i) * ((1 - q s) * (p i * corrChain p (q s) L i)) else 0 := by
        intro l
        have h2 := Real.mul_self_sqrt (hp l)
        split_ifs with h
        · subst h
          linear_combination Real.sqrt (p i) * corrChain p (q s) L i * h2
        · linear_combination Real.sqrt (p i) * q s * corrChain p (q s) L l * h2
      simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    · refine (Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ => ?_).trans
        (ite_eq_right hst).symm
      rcases eq_or_ne a t with rfl | ha
      · simp [hst]
      · simp [ha]

/-- Reduces the averaged map in Section 6 to numbers. -/
theorem meanMap_diagGram {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (q : Fin d → ℝ) (L : ℕ) :
    meanMap (fun _ : Fin L => diagGram κ q) (fun i => Real.sqrt (p i)) =
      Matrix.diagonal fun s => ∑ i, p i * corrChain p (q s) L i := by
  ext s t
  have h : meanMap (fun _ : Fin L => diagGram κ q) (fun i => Real.sqrt (p i)) s t =
      ∑ i, ∑ a, (if a = s then Real.sqrt (p i) else 0) *
        if a = t then Real.sqrt (p i) * corrChain p (q a) L i else 0 := by
    rw [meanMap, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
      rw [gramChain_diagGram hp]; rfl
  rw [h]
  simp only [diagonal_apply]
  rcases eq_or_ne s t with rfl | hst
  · simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
  · simp [hst, hst.symm]

omit [DecidableEq κ] in
/-- Needed for Chebyshev's sum inequality, which compares lists with the same order. -/
theorem corrChain_props {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {q : ℝ} (h0 : 0 ≤ q)
    (h1 : q < 1) (n : ℕ) :
    (∀ i, 0 ≤ corrChain p q n i ∧ corrChain p q n i ≤ 1) ∧
      ∀ i l, p i ≤ p l → corrChain p q n i ≤ corrChain p q n l := by
  have hp1 : ∀ i, p i ≤ 1 := fun i =>
    hs ▸ Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  have hq : 0 ≤ 1 - q := by linarith
  induction n with
  | zero => exact ⟨fun i => ⟨zero_le_one, le_rfl⟩, fun i l _ => le_rfl⟩
  | succ n ih =>
    obtain ⟨hb, hm⟩ := ih
    have hs0 : 0 ≤ ∑ l, p l * corrChain p q n l :=
      Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (hb l).1
    have hs1 : ∑ l, p l * corrChain p q n l ≤ 1 := hs ▸ Finset.sum_le_sum fun l _ =>
      mul_le_of_le_one_right (hp l) (hb l).2
    refine ⟨fun i => ⟨add_nonneg (mul_nonneg h0 hs0) (mul_nonneg hq (mul_nonneg (hp i) (hb i).1)),
      ?_⟩, fun i l hil => ?_⟩
    · have h2 := mul_le_mul_of_nonneg_left hs1 h0
      have h3 := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (hp i) (hb i).2).trans (hp1 i)) hq
      simp only [corrChain]
      linarith
    · have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul hil (hm i l hil) (hb i).1 (hp l)) hq
      simp only [corrChain]
      linarith

omit [DecidableEq κ] in
/-- The step of Section 6 for weights other than the uniform ones, by Chebyshev's sum inequality in
every layer. -/
theorem pow_le_mean_corrChain {p : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {q : ℝ}
    (h0 : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    (q + (1 - q) / Fintype.card κ) ^ n ≤ ∑ i, p i * corrChain p q n i ∧
      ∑ i, p i * corrChain p q n i ≤ 1 := by
  refine ⟨?_, hs ▸ Finset.sum_le_sum fun l _ =>
      mul_le_of_le_one_right (hp l) ((corrChain_props hp hs h0 h1 n).1 l).2⟩
  have hne : Nonempty κ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hs
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  induction n with
  | zero => simp [corrChain, hs]
  | succ n ih =>
    obtain ⟨hb, hm⟩ := corrChain_props hp hs h0 h1 n
    have hmono : Monovary p fun i => p i * corrChain p q n i := fun i l hil => by
      by_contra hcon
      exact absurd (mul_le_mul (not_le.mp hcon).le (hm l i (not_le.mp hcon).le) (hb l).1 (hp i))
        (not_le.mpr hil)
    have h2 := hmono.sum_mul_sum_le_card_mul_sum
    rw [hs, one_mul] at h2
    have h3 : ∑ i, p i * corrChain p q (n + 1) i = q * ∑ i, p i * corrChain p q n i +
        (1 - q) * ∑ i, p i * (p i * corrChain p q n i) := by
      simp only [corrChain, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hs, one_mul, Finset.mul_sum (a := 1 - q)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have h4 : (∑ i, p i * corrChain p q n i) / Fintype.card κ ≤
        ∑ i, p i * (p i * corrChain p q n i) := by
      rw [div_le_iff₀ hc]; linarith
    have hq : 0 ≤ 1 - q := by linarith
    calc _ = (q + (1 - q) / Fintype.card κ) ^ n * (q + (1 - q) / Fintype.card κ) := pow_succ _ _
      _ ≤ (∑ i, p i * corrChain p q n i) * (q + (1 - q) / Fintype.card κ) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = q * ∑ i, p i * corrChain p q n i +
          (1 - q) * ((∑ i, p i * corrChain p q n i) / Fintype.card κ) := by ring
      _ ≤ _ := by rw [h3]; linarith [mul_le_mul_of_nonneg_left h4 hq]

end Mean

/-- The direct part of Section 6 at finite dimension `d`, for every weighted average. -/
theorem exists_diagonal_gram {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) {ρ : ℝ} (r : Fin d → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, r i ≤ d * ρ) :
    ∃ S ∈ gramRegion k d ρ, ∀ (L : ℕ) (p : Fin k → ℝ), p ∈ probVectors k →
      meanLoss (fun _ : Fin L => S) (fun i => Real.sqrt (p i)) ≤ (∑ i, cost k L (r i)) / d := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set q : Fin d → ℝ := fun s => (k * rateInv k (r s) - 1) / (k - 1) with hq
  have hu := fun s => rateInv_mem hk (hr s)
  have hq0 : ∀ s, 0 ≤ q s := fun s => by
    have h : 1 ≤ rateInv k (r s) * k := (div_le_iff₀ (by linarith)).mp (hu s).1
    exact div_nonneg (by linarith) hk1.le
  have hq1 : ∀ s, q s < 1 := fun s => by
    rw [hq]; simp only
    rw [div_lt_one hk1]
    nlinarith [(hu s).2]
  have huq : ∀ s, rateInv k (r s) = (1 + (k - 1) * q s) / k := fun s => by
    rw [hq]; simp only; field_simp; ring
  have hrate : ∀ s, 2 * ((k : ℝ) - 1) * r s =
      -(Real.log (1 + (k - 1) * q s) + (k - 1) * Real.log (1 - q s)) := fun s => by
    rw [← rate_corr hk, ← huq, rate_rateInv hk (hr s)]
  refine ⟨diagGram (Fin k) q, ⟨posDef_diagGram hq0 hq1, fun i s t => ?_, fun A hA => ?_⟩,
    fun L p hp => ?_⟩
  · simp only [diagGram, blockDiagonal_apply, equiMatrix, of_apply, ite_true, Matrix.one_apply]
  · have hsub : (diagGram (Fin k) q).submatrix
        (fun x : {i // i ∈ A} × Fin d => ((x.1 : Fin k), x.2)) (fun x => ((x.1 : Fin k), x.2)) =
        diagGram {i // i ∈ A} q := by
      ext x y
      simp only [submatrix_apply, diagGram, blockDiagonal_apply, equiMatrix, of_apply,
        Subtype.coe_inj]
    obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := ⟨A.card - 1, by omega⟩
    have hcard : Fintype.card {i // i ∈ A} = n + 1 := by simp [hn]
    have hnk : n + 1 ≤ k := by simpa [hn] using A.card_le_univ
    rw [hsub, diagGram, det_blockDiagonal, hn]
    simp only [det_equiMatrix (hq1 _) hcard]
    have hpos1 : ∀ s, 0 < 1 - q s := fun s => by linarith [hq1 s]
    have hpos2 : ∀ s, 0 < 1 + (n : ℝ) * q s := fun s => by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hq0 s); linarith
    rw [Real.log_prod fun s _ => (mul_pos (pow_pos (hpos1 s) n) (hpos2 s)).ne',
      div_le_iff₀ (by positivity), ← Finset.sum_neg_distrib]
    have h1 : ∀ s, -Real.log ((1 - q s) ^ n * (1 + n * q s)) ≤ 2 * n * r s := fun s => by
      rw [Real.log_mul (pow_pos (hpos1 s) n).ne' (hpos2 s).ne', Real.log_pow]
      have h2 := log_group_le hk (hq0 s) hnk
      have h3 := hrate s
      refine le_of_mul_le_mul_left ?_ hk1
      have h4 : ((k : ℝ) - 1) * (2 * n * r s) = n * (2 * ((k : ℝ) - 1) * r s) := by ring
      rw [h4, h3]
      linarith
    refine (Finset.sum_le_sum fun s _ => h1 s).trans ?_
    rw [← Finset.mul_sum]
    have h5 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * n)
    push_cast
    linarith
  · rw [meanLoss, meanMap_diagGram hp.1]
    refine div_le_div_of_nonneg_right ?_ hd0.le
    unfold frobSq
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.sum_eq_single s (fun t _ hst => by simp [hst.symm])
      (fun h => absurd (Finset.mem_univ s) h)]
    obtain ⟨h1, h2⟩ := pow_le_mean_corrChain hp.1 hp.2 (hq0 s) (hq1 s) L
    have h3 : q s + (1 - q s) / (Fintype.card (Fin k) : ℕ) = rateInv k (r s) := by
      rw [huq s, Fintype.card_fin]; field_simp; ring
    rw [h3] at h1
    simp only [Matrix.sub_apply, one_apply_eq, diagonal_apply_eq, cost]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end SharpLossBarrierAveragingAnyFixedNumberJointly
