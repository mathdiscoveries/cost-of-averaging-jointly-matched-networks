/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.PairBlocks
public import SharpLossBarrierAveragingAnyFixedNumberJointly.PairMidpoint
public import SharpLossBarrierAveragingAnyFixedNumberJointly.SpectralLower
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three midpoints cannot all reach the pair value

This file proves the incompatibility statement of Section 8 with a gap that does not depend on the
dimension `d`. If all three midpoints of three models were close to the value of a single pair, then
every pair would have nearly the largest cost in every layer. The joint cost of the three models
would then force one pair to be nearly uncorrelated, and the loss at its midpoint would be too
large.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open Matrix

variable {k d : ℕ}

/-- Needed to read a group cost from block matrices. -/
theorem det_submatrix_of_range {ι τ τ' : Type} [Fintype τ] [Fintype τ'] [DecidableEq τ]
    [DecidableEq τ'] (S : Matrix ι ι ℝ) {g : τ → ι} {g' : τ' → ι} (hg : Function.Injective g)
    (hg' : Function.Injective g') (h : Set.range g = Set.range g') :
    (S.submatrix g g).det = (S.submatrix g' g').det := by
  set σ : τ ≃ τ' := (Equiv.ofInjective g hg).trans
    ((Equiv.subtypeEquivRight fun x => by rw [h]).trans (Equiv.ofInjective g' hg').symm) with hσ
  have h1 : ∀ x, g' (σ x) = g x := fun x => by
    rw [hσ]
    simp only [Equiv.trans_apply]
    rw [Equiv.apply_ofInjective_symm hg']
    rfl
  rw [← det_submatrix_equiv_self σ (S.submatrix g' g'), submatrix_submatrix]
  congr 2 <;> · funext x; exact (h1 x).symm

/-- The two rows of blocks that belong to models `a` and `b`. -/
def pairRows (a b : Fin k) : Fin d ⊕ Fin d → Fin k × Fin d :=
  Sum.elim (fun s => (a, s)) fun s => (b, s)

/-- The three rows of blocks that belong to models `a`, `b` and `c`. -/
def tripleRows (a b c : Fin k) : Fin d ⊕ (Fin d ⊕ Fin d) → Fin k × Fin d :=
  Sum.elim (fun s => (a, s)) (pairRows b c)

/-- Needed to reindex the Gram matrix of a pair. -/
theorem pairRows_injective {a b : Fin k} (hab : a ≠ b) :
    Function.Injective (pairRows (d := d) a b) := by
  rintro (x | x) (y | y) h <;> simp_all [pairRows, hab.symm]

/-- Needed to reindex the Gram matrix of a triple. -/
theorem tripleRows_injective {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (tripleRows (d := d) a b c) := by
  rintro (x | x | x) (y | y | y) h <;>
    simp_all [tripleRows, pairRows, hab.symm, hac.symm, hbc.symm]

/-- The defining bounds of the region, for any listing of the rows of a group of models. -/
theorem region_cost_le (hd : 1 ≤ d) {ρ : ℝ} {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ}
    (hS : S ∈ gramRegion k d ρ) {A : Finset (Fin k)} (hA : 2 ≤ A.card) {τ : Type} [Fintype τ]
    [DecidableEq τ] {g : τ → Fin k × Fin d} (hg : Function.Injective g)
    (hr : Set.range g = {x | x.1 ∈ A}) :
    -Real.log (S.submatrix g g).det ≤ 2 * d * (((A.card : ℝ) - 1) * ρ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h := hS.2.2 A hA
  rw [div_le_iff₀ (by positivity)] at h
  rw [det_submatrix_of_range S hg (g' := fun x : {i // i ∈ A} × Fin d => ((x.1 : Fin k), x.2))]
  · linarith
  · rintro ⟨x, s⟩ ⟨y, t⟩ hxy
    obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
    exact Prod.ext (Subtype.ext h1) h2
  · rw [hr]
    ext ⟨i, s⟩
    simp

/-- The Gram matrix of two models in block form. -/
theorem submatrix_pairRows {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hS : S.IsHermitian)
    (hU : UnitBlocks S) (a b : Fin k) :
    S.submatrix (pairRows a b) (pairRows a b) =
      fromBlocks 1 (corrBlock S a b) (corrBlock S a b).transpose 1 := by
  ext (s | s) (t | t)
  · exact hU a s t
  · rfl
  · exact (hS.apply _ _).symm
  · exact hU b s t

/-- The Gram matrix of three models in block form. -/
theorem submatrix_tripleRows {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hS : S.IsHermitian)
    (hU : UnitBlocks S) (a b c : Fin k) :
    S.submatrix (tripleRows a b c) (tripleRows a b c) =
      fromBlocks 1 (fromCols (corrBlock S a b) (corrBlock S a c))
        (fromCols (corrBlock S a b) (corrBlock S a c)).transpose
        (fromBlocks 1 (corrBlock S b c) (corrBlock S b c).transpose 1) := by
  ext (s | s | s) (t | t | t)
  · exact hU a s t
  · rfl
  · rfl
  · exact (hS.apply _ _).symm
  · exact hU b s t
  · rfl
  · exact (hS.apply _ _).symm
  · exact (hS.apply _ _).symm
  · exact hU c s t

/-- The joint cost bound of Section 8 for three models, centred at model `a`. -/
theorem region_partial_corr_le (hd : 1 ≤ d) {ρ δ : ℝ}
    {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hS : S ∈ gramRegion k d ρ) {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : 2 * d * (ρ - δ) ≤ -Real.log (S.submatrix (pairRows a b) (pairRows a b)).det)
    (h2 : 2 * d * (ρ - δ) ≤ -Real.log (S.submatrix (pairRows a c) (pairRows a c)).det) :
    frobSq (corrBlock S b c - (corrBlock S a b).transpose * corrBlock S a c) ≤ 4 * d * δ := by
  have hU : UnitBlocks S := hS.2.1
  have hpair : ∀ {x y : Fin k}, x ≠ y →
      (S.submatrix (pairRows (d := d) x y) (pairRows x y)).PosDef :=
    fun hxy => hS.1.submatrix (pairRows_injective hxy)
  have htri := hS.1.submatrix (tripleRows_injective (d := d) hab hac hbc)
  have hcard : ({a, b, c} : Finset (Fin k)).card = 3 := Finset.card_eq_three.mpr
    ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h3 := region_cost_le hd hS (A := {a, b, c}) (by omega) (tripleRows_injective hab hac hbc) (by
    ext ⟨i, s⟩
    simp only [tripleRows, pairRows, Set.Sum.elim_range, Set.mem_union, Set.mem_range,
      Prod.mk.injEq, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> simp [h]
    · rintro (h | h | h) <;> simp [h])
  have hp1 := hpair hab
  have hp2 := hpair hac
  rw [submatrix_pairRows hS.1.1 hU] at h1 h2 hp1 hp2
  rw [submatrix_tripleRows hS.1.1 hU] at htri h3
  rw [(pair_block hp1).2.2.1] at h1
  rw [(pair_block hp2).2.2.1] at h2
  have h4 := partial_corr_le htri
  rw [hcard] at h3
  push_cast at h3
  linarith

/-- The midpoint weights of two models, read on these two models. -/
theorem meanLoss_midpoint {L : ℕ} (S : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ)
    {a b : Fin k} (hab : a ≠ b) :
    meanLoss S (fun i => Real.sqrt
        ((Pi.single a (1 / 2) + Pi.single b (1 / 2) : Fin k → ℝ) i)) =
      meanLoss (fun j => (S j).submatrix (Prod.map ![a, b] id) (Prod.map ![a, b] id))
        fun _ => Real.sqrt (1 / 2) := by
  have hf : Function.Injective ![a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [hab.symm]
  rw [meanLoss_restrict hf]
  · congr 1
    funext x
    fin_cases x
    · simp [hab]
    · simp [hab.symm]
  · intro i hi
    have h1 : i ≠ a := fun h => hi ⟨0, by simp [h]⟩
    have h2 : i ≠ b := fun h => hi ⟨1, by simp [h]⟩
    simp [h1, h2]

/-- The first step of Section 8: a midpoint loss near the pair value forces nearly the largest pair
cost in every layer. -/
theorem pair_cost_ge {L : ℕ} (hL : 2 ≤ L) (hd : 1 ≤ d) {ρ δ : ℝ} (hδ : δ ≤ ρ)
    {S : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hS : ∀ j, S j ∈ gramRegion k d ρ)
    {a b : Fin k} (hab : a ≠ b)
    (hloss : meanLoss S (fun i => Real.sqrt
      ((Pi.single a (1 / 2) + Pi.single b (1 / 2) : Fin k → ℝ) i)) < envelope 2 L (ρ - δ))
    (j : Fin L) :
    2 * d * (ρ - L * δ) ≤
      -Real.log ((S j).submatrix (pairRows a b) (pairRows a b)).det := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hf : Function.Injective ![a, b] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [hab.symm]
  have hf2 : Function.Injective (Prod.map ![a, b] (id : Fin d → Fin d)) :=
    hf.prodMap Function.injective_id
  set P : Fin L → Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := fun j =>
    (S j).submatrix (Prod.map ![a, b] id) (Prod.map ![a, b] id) with hP
  have hrange : Set.range (Prod.map ![a, b] (id : Fin d → Fin d)) =
      Set.range (pairRows (d := d) a b) := by
    ext ⟨i, s⟩
    simp only [pairRows, Set.Sum.elim_range, Set.mem_union, Set.mem_range, Prod.exists, Prod.map,
      Fin.exists_fin_two, Prod.mk.injEq]
    simp
  have hdet : ∀ j, (P j).det = ((S j).submatrix (pairRows a b) (pairRows a b)).det := fun j =>
    det_submatrix_of_range (S j) hf2 (pairRows_injective hab) hrange
  have hPd : ∀ j, (P j).PosDef := fun j => (hS j).1.submatrix hf2
  have hPU : ∀ j, UnitBlocks (P j) := fun j i s t => (hS j).2.1 (![a, b] i) s t
  have hup : ∀ j, -Real.log (P j).det ≤ 2 * d * ρ := fun j => by
    have hcard : ({a, b} : Finset (Fin k)).card = 2 := Finset.card_pair hab
    have h := region_cost_le hd (hS j) (A := {a, b}) (by omega) (pairRows_injective hab) (by
      ext ⟨i, s⟩
      simp [pairRows, eq_comm])
    rw [hcard] at h
    rw [hdet]
    push_cast at h
    linarith
  obtain ⟨r, hr, hx, -⟩ := exists_rates_le_meanLoss le_rfl (by omega) hd P hPd hPU
  have hlow := meanLoss_uniform_lower le_rfl (by omega : 1 ≤ L) hd P hPd hPU
  set x := (∑ j, -Real.log (P j).det) / (2 * d * (((2 : ℕ) : ℝ) - 1) * L) with hxdef
  have hx0 : 0 ≤ x := le_trans (div_nonneg (Finset.sum_nonneg fun i _ => hr i) hd0.le) hx
  rw [meanLoss_midpoint S hab] at hloss
  have hx1 : ρ - δ < x := by
    by_contra hcon
    have h := (envelope_strictAntiOn le_rfl hL).antitoneOn (Set.mem_Ici.mpr hx0)
      (Set.mem_Ici.mpr (sub_nonneg.mpr hδ)) (not_lt.mp hcon)
    push_cast at hlow
    exact absurd (hloss.trans_le (h.trans hlow)) (lt_irrefl _)
  rw [hxdef, lt_div_iff₀ (by push_cast; positivity)] at hx1
  rw [← hdet, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at *
  have h2 : ∑ i ∈ Finset.univ.erase j, -Real.log (P i).det ≤ (L - 1) * (2 * d * ρ) := by
    refine (Finset.sum_le_sum fun i _ => hup i).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  push_cast at hx1
  linarith

/-- Section 8 for one layer: the third correlation is small in the units that the midpoint bound
uses. -/
theorem far_block_le (hd : 1 ≤ d) {ρ δ η : ℝ} {S : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ}
    (hS : S ∈ gramRegion k d ρ) {a b c : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ∀ {x y : Fin k}, (x, y) ∈ ({(a, b), (a, c), (b, c), (b, a)} : Set (Fin k × Fin k)) →
      2 * d * (ρ - δ) ≤ -Real.log (S.submatrix (pairRows x y) (pairRows x y)).det)
    (h0 : 0 < η) (hη : η < 1) :
    frobSq (corrBlock S a c) ≤ d * (16 * δ / η ^ 2 + 2 * ρ / -Real.log η) := by
  have hU : UnitBlocks S := hS.2.1
  have e1 := region_partial_corr_le hd hS hab hac hbc (h1 (by simp)) (h1 (by simp))
  have e2 := region_partial_corr_le hd hS hab.symm hbc hac (h1 (by simp)) (h1 (by simp))
  have hT : corrBlock S b a = (corrBlock S a b).transpose := by
    ext s t
    exact (hS.1.1.apply _ _).symm
  rw [hT, transpose_transpose] at e2
  have hA := hS.1.submatrix (pairRows_injective (d := d) hab)
  have hB := hS.1.submatrix (pairRows_injective (d := d) hac)
  have hc := region_cost_le hd hS (A := {a, b}) (by rw [Finset.card_pair hab])
    (pairRows_injective hab) (by
      ext ⟨i, s⟩
      simp [pairRows, eq_comm])
  rw [Finset.card_pair hab] at hc
  rw [submatrix_pairRows hS.1.1 hU] at hA hB hc
  refine (far_corr_le hA hB e1 e2 hc h0 hη).trans (le_of_eq ?_)
  push_cast
  ring

/-- The statement on three midpoints in Section 8, with a gap that is the same for every dimension
`d ≥ 1`. -/
theorem pair_gap (k L : ℕ) (hk : 3 ≤ k) (hL : 2 ≤ L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ d : ℕ, 1 ≤ d →
      ∀ S : Fin L → Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ, (∀ j, S j ∈ gramRegion k d ρ) →
        ∃ p ∈ firstMidpoints k,
          envelope 2 L ρ + ε ≤ meanLoss S fun i => Real.sqrt (p i) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hanti := envelope_strictAntiOn (k := 2) le_rfl hL
  set s : ℝ := 1 - (1 / 2) ^ L with hs
  set E := envelope 2 L ρ with hE
  have hs1 : s ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
    linarith
  have hs0 : 0 < s := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hEs : E < s ^ 2 := by
    have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hρ.le) hρ
    rw [envelope_zero_eq le_rfl, cost, rateInv_zero_eq le_rfl] at h
    exact_mod_cast h
  set x₀ := min (s / 2) ((s ^ 2 - E) / 4) with hx₀
  have hx0 : 0 < x₀ := lt_min (by linarith) (by linarith)
  have hxs : x₀ ≤ s := (min_le_left _ _).trans (by linarith)
  set τ := 2 * x₀ / L with hτ
  have hτ0 : 0 < τ := by positivity
  have hLτ : L * τ / 2 = x₀ := by rw [hτ]; field_simp
  set η := Real.exp (-(4 * ρ / τ ^ 2)) with hη
  have hη0 : 0 < η := Real.exp_pos _
  have hη1 : η < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  set δ := min ρ (τ ^ 2 * η ^ 2 / (32 * L)) with hδ
  have hδ0 : 0 < δ := lt_min hρ (by positivity)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hgap : E < envelope 2 L (ρ - δ) :=
    hanti (Set.mem_Ici.mpr (sub_nonneg.mpr hδρ)) (Set.mem_Ici.mpr hρ.le) (by linarith)
  have hsmall : 16 * (L * δ) / η ^ 2 + 2 * ρ / -Real.log η ≤ τ ^ 2 := by
    have h1 : 16 * (L * δ) / η ^ 2 ≤ τ ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : δ * (32 * L) ≤ τ ^ 2 * η ^ 2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      linarith
    have h3 : 2 * ρ / -Real.log η = τ ^ 2 / 2 := by
      rw [hη, Real.log_exp, neg_neg]; field_simp; norm_num
    linarith
  refine ⟨min ((s ^ 2 - E) / 2) (envelope 2 L (ρ - δ) - E), lt_min (by linarith) (by linarith),
    fun d hd S hS => ?_⟩
  by_contra hcon
  push Not at hcon
  set a : Fin k := ⟨0, by omega⟩ with ha
  set b : Fin k := ⟨1, by omega⟩ with hb
  set c : Fin k := ⟨2, by omega⟩ with hc
  have hab : a ≠ b := by simp [ha, hb]
  have hac : a ≠ c := by simp [ha, hc]
  have hbc : b ≠ c := by simp [hb, hc]
  have hlt : ∀ {x y : Fin k}, x < y → (y : ℕ) < 3 → meanLoss S (fun i => Real.sqrt
      ((Pi.single x (1 / 2) + Pi.single y (1 / 2) : Fin k → ℝ) i)) <
        E + min ((s ^ 2 - E) / 2) (envelope 2 L (ρ - δ) - E) := fun {x y} hxy hy =>
    hcon _ ⟨x, y, hxy, hy, rfl⟩
  have hcost : ∀ {x y : Fin k}, x < y → (y : ℕ) < 3 → ∀ j, 2 * d * (ρ - L * δ) ≤
      -Real.log ((S j).submatrix (pairRows x y) (pairRows x y)).det := fun {x y} hxy hy j =>
    pair_cost_ge hL hd hδρ hS hxy.ne
      ((hlt hxy hy).trans_le (by
        have := min_le_right ((s ^ 2 - E) / 2) (envelope 2 L (ρ - δ) - E)
        linarith)) j
  have hab' : a < b := by simp [ha, hb, Fin.lt_def]
  have hac' : a < c := by simp [ha, hc, Fin.lt_def]
  have hbc' : b < c := by simp [hb, hc, Fin.lt_def]
  have hfar : ∀ j, frobSq (corrBlock (S j) a c) ≤ d * τ ^ 2 := fun j => by
    refine (far_block_le hd (δ := L * δ) (hS j) hab hac hbc (fun {x y} hxy => ?_) hη0 hη1).trans
      (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg d))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcost hab' (by simp [hb]) j
    · exact hcost hac' (by simp [hc]) j
    · exact hcost hbc' (by simp [hc]) j
    · rw [det_submatrix_of_range (S j) (pairRows_injective hab.symm) (pairRows_injective hab)
        (by simp [pairRows, Set.Sum.elim_range, Set.union_comm])]
      exact hcost hab' (by simp [hb]) j
  have hpd : ∀ j, (fromBlocks 1 (corrBlock (S j) a c) (corrBlock (S j) a c).transpose 1).PosDef :=
    fun j => by
      rw [← submatrix_pairRows (hS j).1.1 (hS j).2.1]
      exact (hS j).1.submatrix (pairRows_injective hac)
  have hblock : ∀ j (x y : Fin 2), x ≠ y →
      corrBlock ((S j).submatrix (Prod.map ![a, c] id) (Prod.map ![a, c] id)) x y =
        corrBlock (S j) a c ∨
      corrBlock ((S j).submatrix (Prod.map ![a, c] id) (Prod.map ![a, c] id)) x y =
        (corrBlock (S j) a c).transpose := fun j x y hxy => by
    fin_cases x <;> fin_cases y
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · refine Or.inr ?_
      ext s t
      exact ((hS j).1.1.apply _ _).symm
    · exact absurd rfl hxy
  have hfin := midpoint_loss_ge hd
    (fun j => (S j).submatrix (Prod.map ![a, c] id) (Prod.map ![a, c] id))
    (fun j i s t => (hS j).2.1 (![a, c] i) s t) (τ := τ) (fun j x y hxy => ?_)
    (fun j x y hxy X => ?_) (by rw [hLτ]; exact hxs)
  · rw [← meanLoss_midpoint S hac, hLτ] at hfin
    have h1 := hfin.trans_lt (hlt hac' (by simp [hc]))
    have h2 := min_le_left ((s ^ 2 - E) / 2) (envelope 2 L (ρ - δ) - E)
    have h3 : x₀ ≤ (s ^ 2 - E) / 4 := min_le_right _ _
    nlinarith [sq_nonneg x₀, mul_nonneg hx0.le (sub_nonneg.mpr hs1)]
  · have h1 : frobSq (corrBlock ((S j).submatrix (Prod.map ![a, c] id) (Prod.map ![a, c] id)) x y) =
        frobSq (corrBlock (S j) a c) := by
      rcases hblock j x y hxy with h | h <;> rw [h]
      exact frobSq_transpose _
    rw [h1]
    refine (Real.sqrt_le_sqrt (hfar j)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hτ0.le]
  · obtain ⟨h1, h2, -, -⟩ := pair_block (hpd j)
    rcases hblock j x y hxy with h | h <;> rw [h]
    · exact frobSq_corr_mul_le h1.posSemidef X
    · exact frobSq_corr_mul_le (by rw [transpose_transpose]; exact h2.posSemidef) X

end SharpLossBarrierAveragingAnyFixedNumberJointly
