/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.Asymptotics
public import SharpLossBarrierAveragingAnyFixedNumberJointly.OuterScore
import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussOuter
import SharpLossBarrierAveragingAnyFixedNumberJointly.Net
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The outer bound for joint matching

The conclusion of Section 1 of the written proof: outside an event of probability at most
`exp(-3 d³)`, the Gram matrix of every signed matching is within `O(√(log d / d))` of the region.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Filter Topology Matrix
open scoped Matrix.Norms.L2Operator

/-- A positive semidefinite matrix with unit diagonal has entries in `[-1, 1]`, so the tests lie in
the cube that is cut into cells. -/
theorem abs_apply_le_one {n : Type} [Fintype n] [DecidableEq n] {V : Matrix n n ℝ}
    (hV : V.PosSemidef) (h1 : ∀ u, V u u = 1) (u v : n) : |V u v| ≤ 1 := by
  have hsym : V v u = V u v := by
    have := hV.isHermitian.apply u v
    simpa using this
  have key : ∀ e : ℝ, 0 ≤ 1 + e * V u v + e * V u v + e * e := by
    intro e
    have h2 := hV.dotProduct_mulVec_nonneg (Pi.single u 1 + e • Pi.single v 1)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, Matrix.mulVec_single_one, single_one_dotProduct,
      Matrix.col_apply, smul_eq_mul, h1, hsym] at h2
    linarith
  rw [abs_le]
  constructor
  · linarith [key 1]
  · linarith [key (-1)]

/-- Markov's inequality for the exponential of the score, with (2) of Section 1. -/
theorem measure_high_le {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} {C b θ : ℝ}
    (V : Matrix (κ × Fin d) (κ × Fin d) ℝ)
    (hV : ∫⁻ z, ENNReal.ofReal (Real.exp (score V z)) ∂(Measure.pi fun _ : κ => sphereLaw d) ≤
      ENNReal.ofReal (Real.exp (C / b))) :
    Measure.pi (fun _ : κ => sphereLaw d) {z | θ < score V z} ≤
      ENNReal.ofReal (Real.exp (C / b - θ)) := by
  have hm : Measurable fun z : κ → Fin d → ℝ => ENNReal.ofReal (Real.exp (score V z)) := by
    unfold score; fun_prop
  have h1 := mul_meas_ge_le_lintegral (μ := Measure.pi fun _ : κ => sphereLaw d) hm
    (ENNReal.ofReal (Real.exp θ))
  have h2 : Measure.pi (fun _ : κ => sphereLaw d) {z | θ < score V z} ≤
      Measure.pi (fun _ : κ => sphereLaw d)
        {z | ENNReal.ofReal (Real.exp θ) ≤ ENNReal.ofReal (Real.exp (score V z))} :=
    measure_mono fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_lt hz))
  have h3 := (mul_le_mul_right h2 (ENNReal.ofReal (Real.exp θ))).trans (h1.trans hV)
  have h4 : ENNReal.ofReal (Real.exp (C / b - θ)) =
      (ENNReal.ofReal (Real.exp θ))⁻¹ * ENNReal.ofReal (Real.exp (C / b)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_neg, ← Real.exp_add]
    ring_nf
  rw [h4, mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h3

/-- The expected number of high tuples per block is a negligible power of `d`. -/
theorem eventually_high_count_le (k : ℕ) {ρ C : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, 2 ≤ s → s ≤ k →
      Real.exp 1 * (2 * d * (2 * blockCount ρ d * d) ^ (s - 1) *
        Real.exp (C / slack d - d * ((s - 1) * ρ + slack d))) ≤ 1 / (2 * (d : ℝ) ^ 3) := by
  filter_upwards [eventually_log_ge (max 1 (2 * C)), eventually_ge_atTop 1,
    eventually_pow_le_exp_slack (Real.exp 1 * 4 ^ k * 2) (k + 3) (show (0 : ℝ) < 1 / 2 by norm_num)]
    with d hlog hd hpow s hs2 hsk
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hb := slack_pos ((le_max_left _ _).trans hlog)
  set b := slack d with hbdef
  have h1 : C / b ≤ 1 / 2 * (d * b) := by
    rw [div_le_iff₀ hb]
    have := mul_slack_sq hd
    rw [← hbdef] at this
    have h2 := (le_max_right (1 : ℝ) (2 * C)).trans hlog
    nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hc := blockCount_le hρ.le d
  have h3 : (2 * (blockCount ρ d : ℝ) * d) ^ t ≤ (4 * d) ^ t * Real.exp (d * (t * ρ)) := by
    have h4 : (4 * (d : ℝ)) ^ t * Real.exp (d * (t * ρ)) = (4 * d * Real.exp (ρ * d)) ^ t := by
      rw [mul_pow (4 * (d : ℝ)), ← Real.exp_nat_mul]; ring_nf
    rw [h4]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    nlinarith
  rw [Nat.add_sub_cancel]
  push_cast
  rw [add_sub_cancel_right, le_div_iff₀ (by positivity)]
  have h5 : Real.exp (C / b - d * (t * ρ + b)) ≤
      Real.exp (-(1 / 2 * (d * b))) * Real.exp (-(d * (t * ρ))) := by
    rw [← Real.exp_add, Real.exp_le_exp]; linarith
  have h6 : 2 * (d : ℝ) * (4 * d) ^ t ≤ (4 * d) ^ k := by
    calc 2 * (d : ℝ) * (4 * d) ^ t ≤ 4 * d * (4 * d) ^ t := by gcongr; norm_num
      _ = (4 * d) ^ (t + 1) := by rw [pow_succ]; ring
      _ ≤ (4 * d) ^ k := pow_le_pow_right₀ (by linarith) hsk
  calc Real.exp 1 * (2 * d * (2 * blockCount ρ d * d) ^ t * Real.exp (C / b - d * (t * ρ + b))) *
        (2 * (d : ℝ) ^ 3) ≤
      Real.exp 1 * (2 * d * ((4 * d) ^ t * Real.exp (d * (t * ρ))) *
        (Real.exp (-(1 / 2 * (d * b))) * Real.exp (-(d * (t * ρ))))) * (2 * (d : ℝ) ^ 3) := by
          gcongr
    _ = Real.exp 1 * (2 * d * (4 * d) ^ t) * (2 * (d : ℝ) ^ 3) * Real.exp (-(1 / 2 * (d * b))) *
        (Real.exp (d * (t * ρ)) * Real.exp (-(d * (t * ρ)))) := by ring
    _ = Real.exp 1 * (2 * d * (4 * d) ^ t) * (2 * (d : ℝ) ^ 3) * Real.exp (-(1 / 2 * (d * b))) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.exp 1 * (4 * d) ^ k * (2 * (d : ℝ) ^ 3) * Real.exp (-(1 / 2 * (d * b))) := by gcongr
    _ = (Real.exp 1 * 4 ^ k * 2) * (d : ℝ) ^ (k + 3) * Real.exp (-(1 / 2 * (d * b))) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ Real.exp (1 / 2 * (d * b)) * Real.exp (-(1 / 2 * (d * b))) := by gcongr
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The errors from the packing and from the net fit into the slack `2 b` of the constraint. -/
theorem outer_error_le {k d c s : ℕ} {b M : ℝ} (hd : 1 ≤ d) (hs : s ≤ k) (hb : 0 < b)
    (hdb : 4 * (k : ℝ) ^ 2 ≤ d * b ^ 2) (hc : (d : ℝ) ^ 3 ≤ c) (hM : M ≤ c / (d : ℝ) ^ 3 + 1) :
    2 * (M * (s : ℝ) ^ 2 * d / (b * c)) + 3 * ((s * d : ℝ) ^ 2 * (1 / (d : ℝ) ^ 3 / b)) ≤
      2 * d * b := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hc0 : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) hc
  have hsk : (s : ℝ) ≤ k := by exact_mod_cast hs
  have h1 : M ≤ 2 * c / (d : ℝ) ^ 3 := by
    have : 1 ≤ c / (d : ℝ) ^ 3 := (one_le_div (by positivity)).mpr hc
    have h2 : 2 * c / (d : ℝ) ^ 3 = c / (d : ℝ) ^ 3 + c / (d : ℝ) ^ 3 := by ring
    linarith
  have h2 : M * (s : ℝ) ^ 2 * d / (b * c) ≤ 2 * (k : ℝ) ^ 2 / b := by
    calc M * (s : ℝ) ^ 2 * d / (b * c) ≤ (2 * c / (d : ℝ) ^ 3) * (k : ℝ) ^ 2 * d / (b * c) := by
          gcongr
      _ = 2 * (k : ℝ) ^ 2 / b * (1 / (d : ℝ) ^ 2) := by field_simp
      _ ≤ 2 * (k : ℝ) ^ 2 / b * 1 := by
          gcongr
          exact (div_le_one (by positivity)).mpr (one_le_pow₀ hd1)
      _ = _ := mul_one _
  have h3 : (s * d : ℝ) ^ 2 * (1 / (d : ℝ) ^ 3 / b) ≤ (k : ℝ) ^ 2 / b := by
    calc (s * d : ℝ) ^ 2 * (1 / (d : ℝ) ^ 3 / b) ≤ (k * d : ℝ) ^ 2 * (1 / (d : ℝ) ^ 3 / b) := by
          gcongr
      _ = (k : ℝ) ^ 2 / b * (1 / d) := by field_simp
      _ ≤ (k : ℝ) ^ 2 / b * 1 := by
          gcongr
          exact (div_le_one hd0).mpr hd1
      _ = _ := mul_one _
  have h4 : (k : ℝ) ^ 2 / b ≤ d * b / 4 := by
    rw [div_le_iff₀ hb]; nlinarith
  have h5 : 2 * (k : ℝ) ^ 2 / b = 2 * ((k : ℝ) ^ 2 / b) := by ring
  rw [h5] at h2
  have h6 : 0 < d * b := by positivity
  linarith

/-- **The outer bound of Section 1**, for one hidden layer. -/
theorem outer_bound (k L : ℕ) (hk : 2 ≤ k) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ d : ℕ in atTop, ∀ j : Fin L,
      ∃ Bad : Set (Fin k × Fin L × Fin (blockCount ρ d) → Matrix.orthogonalGroup (Fin d) ℝ),
        (haarStackLaw k L (blockCount ρ d) d).real Bad ≤ Real.exp (-(3 * (d : ℝ) ^ 3)) ∧
        ∀ F ∉ Bad, ∀ cls P, IsLabeling cls P →
          ∃ S' ∈ gramRegion k d ρ,
            ‖layerGram F P j - S'‖ ≤ (1 + 2 / ρ) * (k + 1) * slack d := by
  classical
  obtain ⟨C, hC, hscore⟩ := lintegral_exp_score_le k
  filter_upwards [eventually_high_count_le k (C := C) hρ, eventually_log_ge (max 1 (4 * k ^ 2)),
    eventually_ge_atTop 1, eventually_slack_le (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_pow_le_blockCount 1 3 hρ, eventually_net_mul_exp_le k 3 3 (2 ^ k) hρ]
    with d hcount hlog hd hb2 hc3 hnet j
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hb := slack_pos ((le_max_left _ _).trans hlog)
  have hdb : 4 * (k : ℝ) ^ 2 ≤ d * slack d ^ 2 := by
    rw [mul_slack_sq hd]; exact (le_max_right _ _).trans hlog
  set b := slack d
  set c := blockCount ρ d
  have hc1 : 1 ≤ c := one_le_blockCount ρ d
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  rw [one_mul] at hc3
  set M : ℕ := ⌈(c : ℝ) / (d : ℝ) ^ 3⌉₊
  have hM1 : (c : ℝ) / (d : ℝ) ^ 3 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ c / (d : ℝ) ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- the tests for one set of models and their net
  let tests : (A : Finset (Fin k)) →
      Set ((({i // i ∈ A} × Fin d) × ({i // i ∈ A} × Fin d)) → ℝ) := fun A =>
    {t | (Matrix.of fun u v => t (u, v)).PosDef ∧ UnitBlocks (Matrix.of fun u v => t (u, v)) ∧
      ((Matrix.of fun u v => t (u, v)) -
        b • (1 : Matrix ({i // i ∈ A} × Fin d) ({i // i ∈ A} × Fin d) ℝ)).PosSemidef}
  have hN : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  have hnets := fun A => exists_net (tests A) (fun t ht u => by
    exact abs_apply_le_one ht.1.posSemidef (fun x => by rw [ht.2.1, Matrix.one_apply_eq]) u.1 u.2)
    (d ^ 3) hN
  choose net hnetmem hnetcard hnetnear using hnets
  let θ : Finset (Fin k) → ℝ := fun A => d * (((A.card : ℝ) - 1) * ρ + b)
  let As : Finset (Finset (Fin k)) := Finset.univ.filter fun A => 2 ≤ A.card
  let bad : (A : Finset (Fin k)) → ((({i // i ∈ A} × Fin d) × ({i // i ∈ A} × Fin d)) → ℝ) →
      Set (Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) := fun A t =>
    {F | ∃ i₀ : {i // i ∈ A}, HasPacking (fun i : {i // i ∈ A} => i.1) j i₀
      {z | θ A < score (Matrix.of fun u v => t (u, v)) z} M F ∧
      ∀ i : {i // i ∈ A}, i₀.1 ≤ i.1}
  have hbad : ∀ A ∈ As, ∀ t ∈ net A, (haarStackLaw k L c d).real (bad A t) ≤
      Real.exp (-(c / (2 * (d : ℝ) ^ 3))) := by
    intro A hA t ht
    have hA2 : 2 ≤ A.card := (Finset.mem_filter.mp hA).2
    have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
    obtain ⟨h1, h2, h3⟩ := hnetmem A t ht
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ : {i // i ∈ A} := ⟨A.min' hAne, A.min'_mem hAne⟩
    have hsub : bad A t ⊆ {F | HasPacking (fun i : {i // i ∈ A} => i.1) j i₀
        {z | θ A < score (Matrix.of fun u v => t (u, v)) z} M F} := by
      rintro F ⟨i₁, hF, hmin⟩
      have : i₁ = i₀ := Subtype.ext (le_antisymm (hmin i₀) (A.min'_le _ i₁.2))
      rwa [← this]
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    have hm : MeasurableSet {z : {i // i ∈ A} → Fin d → ℝ |
        θ A < score (Matrix.of fun u v => t (u, v)) z} := by
      refine measurableSet_lt measurable_const ?_
      unfold score; fun_prop
    have h4 := measure_high_le (θ := θ A) (Matrix.of fun u v => t (u, v))
      (hscore {i // i ∈ A} (by rw [Fintype.card_coe]; exact hAk) d hd _ h1 h2 b hb (by linarith) h3)
    refine (measure_hasPacking_le hd (fun i : {i // i ∈ A} => i.1) Subtype.val_injective j i₀ _ hm M
      (Real.exp_pos _).le h4).trans ?_
    rw [Fintype.card_coe, Real.exp_le_exp]
    have h5 := mul_le_mul_of_nonneg_left (hcount A.card hA2 hAk) hc0.le
    have h6 : (c : ℝ) / (d : ℝ) ^ 3 = c / (2 * (d : ℝ) ^ 3) + c * (1 / (2 * (d : ℝ) ^ 3)) := by
      field_simp; ring
    linarith
  refine ⟨⋃ A ∈ As, ⋃ t ∈ net A, bad A t, ?_, ?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h1 : ∀ A ∈ As, (haarStackLaw k L c d).real (⋃ t ∈ net A, bad A t) ≤
        (3 * (d : ℝ) ^ 3) ^ (k * d) ^ 2 * Real.exp (-(c / (2 * (d : ℝ) ^ 3))) := by
      intro A hA
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum (hbad A hA)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h2 : ((net A).card : ℝ) ≤ (3 * (d : ℝ) ^ 3) ^
          Fintype.card (({i // i ∈ A} × Fin d) × ({i // i ∈ A} × Fin d)) := by
        exact_mod_cast hnetcard A
      refine h2.trans (pow_le_pow_right₀ ?_ ?_)
      · have := one_le_pow₀ (n := 3) hd1
        linarith
      · have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, sq]
        gcongr
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (As.card : ℝ) ≤ 2 ^ k := by
      have : As.card ≤ 2 ^ k := by
        refine (Finset.card_filter_le _ _).trans ?_
        simp
      exact_mod_cast this
    refine le_trans ?_ hnet
    rw [mul_assoc]
    gcongr
  · intro F hF cls P hP
    simp only [Set.mem_iUnion, not_exists] at hF
    refine exists_gramRegion_near (by omega) hd (layerGram_posSemidef F P j)
      (layerGram_unitBlocks F hP hc1 j) hρ hb hb2 fun A hA2 => ?_
    have hA : A ∈ As := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2⟩
    have hAk : A.card ≤ k := by simpa using Finset.card_le_univ A
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    let i₀ : {i // i ∈ A} := ⟨A.min' hAne, A.min'_mem hAne⟩
    set T := (1 - b) • subGram A (layerGram F P j) +
      b • (1 : Matrix ({i // i ∈ A} × Fin d) ({i // i ∈ A} × Fin d) ℝ) with hT
    have hSA : (subGram A (layerGram F P j)).PosSemidef := (layerGram_posSemidef F P j).submatrix _
    have hTmem : (fun u => T u.1 u.2) ∈ tests A := by
      refine ⟨Matrix.PosDef.posSemidef_add (hSA.smul (by linarith)) (Matrix.PosDef.one.smul hb),
        fun i s s' => ?_, ?_⟩
      · have h1 : subGram A (layerGram F P j) (i, s) (i, s') =
            (1 : Matrix (Fin d) (Fin d) ℝ) s s' := layerGram_unitBlocks F hP hc1 j i.1 s s'
        simp only [hT, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1,
          Matrix.one_apply, Prod.mk.injEq, true_and]
        ring
      · have h1 : (Matrix.of fun u v => T u v) - b • (1 : Matrix _ _ ℝ) =
            (1 - b) • subGram A (layerGram F P j) := by
          rw [hT]; exact add_sub_cancel_right _ _
        rw [h1]
        exact hSA.smul (by linarith)
    obtain ⟨t, ht, hnear⟩ := hnetnear A _ hTmem
    obtain ⟨h1, h2, h3⟩ := hnetmem A t ht
    have hθ : 0 ≤ θ A := by
      have : (2 : ℝ) ≤ A.card := by exact_mod_cast hA2
      have : 0 ≤ ((A.card : ℝ) - 1) * ρ := mul_nonneg (by linarith) hρ.le
      positivity
    have hpack : ¬ HasPacking (fun i : {i // i ∈ A} => i.1) j i₀
        {z | θ A < score (Matrix.of fun u v => t (u, v)) z} M F := fun h =>
      hF A hA t ht ⟨i₀, h, fun i => A.min'_le _ i.2⟩
    have h4 := neg_log_det_le_of_not_hasPacking hc1 hd F hP j A i₀ h1 h2 hb hb2 hθ h3
      (δ := 1 / (d : ℝ) ^ 3)
      (fun u v => by have h := hnear (u, v); rw [Nat.cast_pow] at h; exact h) hpack
    have h5 := outer_error_le (s := A.card) hd hAk hb hdb hc3 hM2
    refine h4.trans ?_
    have h6 : 2 * θ A = 2 * d * ((A.card - 1) * ρ + b) := by simp only [θ]; ring
    rw [h6]
    linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
