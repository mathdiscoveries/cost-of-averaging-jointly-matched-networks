/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussRadial
public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussTail

/-!
# The truncated likelihood on the product of spheres

The weight `W` of Section 3 of the written proof is the likelihood `exp ℓ_T`, cut off where a
marginal score is too large. Here it is averaged over the independent radii, which gives a function
`W°` on the product of spheres. This file proves the bounds (6) and (7) for `W°`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory Matrix

/-- The event on which every marginal score `ℓ_{T_A}` with `|A| ≥ 2` is at most the cutoff
`d ((|A| - 1) ρ - b)`. -/
def scoreEvent {κ : Type} {d : ℕ} (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) :
    Set (κ → Fin d → ℝ) :=
  open scoped Classical in
  {x | ∀ A : Finset κ, 2 ≤ A.card →
    score (subGram A T) (fun i => x i) ≤ d * ((A.card - 1) * ρ - b)}

/-- The truncated likelihood `W°`: the likelihood on the cutoff event, averaged over independent
radii. Its argument is a point of the product of spheres. -/
def sphereTilt {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) (z : κ → Fin d → ℝ) : ENNReal :=
  ∫⁻ g, (scoreEvent T ρ b).indicator (fun x => ENNReal.ofReal (Real.exp (score T x)))
    (fun i s => radius (g i) * z i s) ∂(Measure.pi fun _ : κ => normalLaw d)

/-- The projection of every block to the sphere. -/
def toSpheres {κ : Type} {d : ℕ} (x : κ → Fin d → ℝ) : κ → Fin d → ℝ := fun i => toSphere (x i)

/-- The blockwise projection is measurable. -/
@[fun_prop]
theorem measurable_toSpheres {κ : Type} {d : ℕ} : Measurable (toSpheres (κ := κ) (d := d)) := by
  unfold toSpheres; fun_prop

/-- The cutoff event is measurable. -/
theorem measurableSet_scoreEvent {κ : Type} [Fintype κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) : MeasurableSet (scoreEvent T ρ b) := by
  classical
  have h : scoreEvent T ρ b = ⋂ A : Finset κ, ⋂ _ : 2 ≤ A.card,
      {x | score (subGram A T) (fun i => x i) ≤ d * ((A.card - 1) * ρ - b)} := by
    ext x
    simp only [scoreEvent, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine MeasurableSet.iInter fun A => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (by fun_prop) measurable_const

/-- The cut off likelihood is measurable. -/
theorem measurable_cut {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) :
    Measurable ((scoreEvent T ρ b).indicator fun x => ENNReal.ofReal (Real.exp (score T x))) :=
  Measurable.indicator (by fun_prop) (measurableSet_scoreEvent T ρ b)

/-- The truncated likelihood is measurable, so that it can weight the product of spheres. -/
theorem measurable_sphereTilt {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) : Measurable (sphereTilt T ρ b) := by
  have h : Measurable fun p : (κ → Fin d → ℝ) × (κ → Fin d → ℝ) =>
      (scoreEvent T ρ b).indicator (fun x => ENNReal.ofReal (Real.exp (score T x)))
        (fun i s => radius (p.2 i) * p.1 i s) :=
    (measurable_cut T ρ b).comp (by fun_prop)
  exact h.lintegral_prod_right'

/-- Integrals against `W°` are integrals under `E_T` over the cutoff event, by the independence of
radii and directions. All three properties of `W°` come from this identity. -/
theorem lintegral_mul_sphereTilt {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (hd : 1 ≤ d)
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) (φ : (κ → Fin d → ℝ) → ENNReal)
    (hφ : Measurable φ) :
    ∫⁻ z, φ z * sphereTilt T ρ b z ∂(Measure.pi fun _ : κ => sphereLaw d) =
      ∫⁻ x in scoreEvent T ρ b, φ (toSpheres x) ∂tiltLaw T := by
  set μ := Measure.pi fun _ : κ => sphereLaw d with hμ
  set γ := Measure.pi fun _ : κ => normalLaw d with hγ
  set w := (scoreEvent T ρ b).indicator fun x => ENNReal.ofReal (Real.exp (score T x)) with hw
  have hwm : Measurable w := measurable_cut T ρ b
  have hE := measurableSet_scoreEvent T ρ b
  have hφs : Measurable fun x : κ → Fin d → ℝ => φ (toSpheres x) := by fun_prop
  have h1 : ∫⁻ x in scoreEvent T ρ b, φ (toSpheres x) ∂tiltLaw T =
      ∫⁻ x, w x * φ (toSpheres x) ∂γ := by
    rw [tiltLaw, restrict_withDensity hE, lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop) hφs, ← lintegral_indicator hE]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ scoreEvent T ρ b <;> simp [hw, hx]
  have h2 : ∀ z, φ z * sphereTilt T ρ b z =
      ∫⁻ g, φ z * w (fun i s => radius (g i) * z i s) ∂γ := by
    intro z
    rw [lintegral_const_mul]
    · rfl
    · exact hwm.comp (by fun_prop)
  simp_rw [h1, h2]
  rw [hγ, lintegral_pi_normalLaw hd (fun x => w x * φ (toSpheres x)) (hwm.mul hφs),
    lintegral_lintegral_swap]
  · refine lintegral_congr_ae ?_
    have hr : ∀ᵐ g ∂(Measure.pi fun _ : κ => normalLaw d), ∀ i, 0 < radius (g i) := by
      rw [ae_all_iff]
      exact fun i => (Measure.tendsto_eval_ae_ae
        (μ := fun _ : κ => normalLaw d) (i := i)).eventually (ae_radius_pos hd)
    have hz : ∀ᵐ z ∂μ, ∀ i, ∑ s, z i s ^ 2 = (d : ℝ) := by
      rw [ae_all_iff]
      exact fun i => (Measure.tendsto_eval_ae_ae
        (μ := fun _ : κ => sphereLaw d) (i := i)).eventually (sphere_norm hd)
    filter_upwards [hr] with g hg
    refine lintegral_congr_ae ?_
    filter_upwards [hz] with z hz
    have : toSpheres (fun i s => radius (g i) * z i s) = z := by
      ext1 i
      exact toSphere_mul_sphere hd (hg i) (z i) (hz i)
    simp only [this]
    rw [mul_comm]
  · refine Measurable.aemeasurable ?_
    refine (hφ.comp measurable_fst).mul (hwm.comp ?_)
    fun_prop

/-- The blockwise projection carries independent normal blocks to the product of spheres. -/
theorem lintegral_toSpheres {κ : Type} [Fintype κ] {d : ℕ} (φ : (κ → Fin d → ℝ) → ENNReal)
    (hφ : Measurable φ) :
    ∫⁻ x, φ (toSpheres x) ∂(Measure.pi fun _ : κ => normalLaw d) =
      ∫⁻ z, φ z ∂(Measure.pi fun _ : κ => sphereLaw d) := by
  have h := Measure.pi_map_pi (μ := fun _ : κ => normalLaw d) (f := fun _ => toSphere (d := d))
    (hμ := fun _ => by change SigmaFinite (sphereLaw d); infer_instance)
    (fun _ => measurable_toSphere.aemeasurable)
  change _ = Measure.pi fun _ : κ => sphereLaw d at h
  rw [← h, lintegral_map hφ (by fun_prop)]
  rfl

/-- For one block the marginal is standard normal, so its likelihood is one. -/
theorem tiltLaw_subGram_card_one {κ : Type} [DecidableEq κ] {d : ℕ}
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hu : UnitBlocks T) {A : Finset κ}
    (hA : A.card = 1) :
    tiltLaw (subGram A T) = Measure.pi fun _ : {i // i ∈ A} => normalLaw d := by
  have h1 : subGram A T = 1 := by
    ext x y
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
    obtain ⟨⟨i, hi⟩, s⟩ := x
    obtain ⟨⟨j, hj⟩, t⟩ := y
    obtain rfl := Finset.mem_singleton.1 hi
    obtain rfl := Finset.mem_singleton.1 hj
    simp only [subGram, submatrix_apply, hu j s t, one_apply, Prod.mk.injEq, true_and]
  have h2 : ∀ z : {i // i ∈ A} → Fin d → ℝ, score (subGram A T) z = 0 := by
    intro z; simp [score, h1]
  unfold tiltLaw
  simp_rw [h2]
  simp

/-- The conditional bound (7) of Section 3 in integrated form: given the blocks in `A`, the mean of
`W°` is at most the cutoff for `A`, and at most one when `A` is one block. -/
theorem lintegral_marginal_sphereTilt_le {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}
    (hd : 1 ≤ d) {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T)
    (ρ b : ℝ) (A : Finset κ) (hA : A.Nonempty) (φ : ({i // i ∈ A} → Fin d → ℝ) → ENNReal)
    (hφ : Measurable φ) :
    ∫⁻ z, φ (fun i => z i) * sphereTilt T ρ b z ∂(Measure.pi fun _ : κ => sphereLaw d) ≤
      (if A.card = 1 then 1 else ENNReal.ofReal (Real.exp (d * ((A.card - 1) * ρ - b)))) *
        ∫⁻ y, φ y ∂(Measure.pi fun _ : {i // i ∈ A} => sphereLaw d) := by
  have hres : Measurable fun (z : κ → Fin d → ℝ) (i : {i // i ∈ A}) => z i := by fun_prop
  rw [lintegral_mul_sphereTilt hd T ρ b (fun z => φ fun i => z i) (hφ.comp hres),
    ← lintegral_toSpheres φ hφ]
  split_ifs with h1
  · rw [one_mul, ← tiltLaw_subGram_card_one hu h1, ← map_restrict_tiltLaw hT A,
      lintegral_map (by fun_prop) hres]
    exact setLIntegral_le_lintegral _ _
  · have h2 : 2 ≤ A.card := by have := hA.card_pos; omega
    set c : ℝ := d * ((A.card - 1) * ρ - b) with hc
    set S : Set ({i // i ∈ A} → Fin d → ℝ) := {y | score (subGram A T) y ≤ c} with hS
    have hSm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
    calc ∫⁻ x in scoreEvent T ρ b, φ (fun i => toSpheres x i) ∂tiltLaw T
        ≤ ∫⁻ x in (fun (z : κ → Fin d → ℝ) (i : {i // i ∈ A}) => z i) ⁻¹' S,
            φ (fun i => toSpheres x i) ∂tiltLaw T := by
          refine lintegral_mono_set fun x hx => ?_
          have := hx A h2
          simp only [hS, Set.mem_preimage, Set.mem_ofPred_eq]
          convert this
      _ = ∫⁻ y in S, φ (toSpheres y) ∂tiltLaw (subGram A T) := by
          rw [← map_restrict_tiltLaw hT A, setLIntegral_map hSm (by fun_prop) hres]
          rfl
      _ = ∫⁻ y in S, ENNReal.ofReal (Real.exp (score (subGram A T) y)) * φ (toSpheres y)
            ∂(Measure.pi fun _ : {i // i ∈ A} => normalLaw d) := by
          rw [tiltLaw, restrict_withDensity hSm,
            lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
          rfl
      _ ≤ ∫⁻ y in S, ENNReal.ofReal (Real.exp c) * φ (toSpheres y)
            ∂(Measure.pi fun _ : {i // i ∈ A} => normalLaw d) := by
          refine setLIntegral_mono (by fun_prop) fun y hy => ?_
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hy)) _
      _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp c) * φ (toSpheres y)
            ∂(Measure.pi fun _ : {i // i ∈ A} => normalLaw d) := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_const_mul _ (by fun_prop)

/-- The mean of `W°` is the `E_T` probability of the cutoff event, since `W°` averages the
likelihood over independent radii. -/
theorem lintegral_sphereTilt {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (hd : 1 ≤ d)
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) :
    ∫⁻ z, sphereTilt T ρ b z ∂(Measure.pi fun _ : κ => sphereLaw d) =
      tiltLaw T (scoreEvent T ρ b) := by
  have h := lintegral_mul_sphereTilt hd T ρ b (fun _ => 1) measurable_const
  simpa using h

/-- The cutoff event has probability close to one: this is (6) of Section 3, by the choice of the gap
`D b`. Off the event at least one marginal score exceeds its mean by at least `(D - 1) b d`,
where `D = k³ + M + 2`. At `t = b` the tail is bounded by an inverse power of `d`. -/
theorem tiltLaw_compl_scoreEvent_le {k M d : ℕ} (hd : 1 ≤ d) (hdk : 2 ^ k ≤ d)
    (hbk : Real.sqrt (Real.log d / d) * k ≤ 1 / 2)
    {T : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T) {ρ : ℝ}
    (hρ : ∀ A : Finset (Fin k), 2 ≤ A.card → -Real.log (subGram A T).det / (2 * d) ≤
      (A.card - 1) * (ρ - ((k : ℝ) ^ 3 + M + 2) * Real.sqrt (Real.log d / d))) :
    tiltLaw T (scoreEvent T ρ (Real.sqrt (Real.log d / d)))ᶜ ≤
      ENNReal.ofReal (((d : ℝ) ^ M)⁻¹) := by
  set b := Real.sqrt (Real.log d / d) with hb
  have hd0 : (0 : ℝ) < d := by positivity
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 * d = Real.log d := by
    rw [hb, Real.sq_sqrt (by positivity)]; field_simp
  set F : Finset (Finset (Fin k)) := Finset.univ.filter fun A => 2 ≤ A.card with hF
  set c : Finset (Fin k) → ℝ := fun A => d * ((A.card - 1) * ρ - b) with hc
  have hsub : (scoreEvent T ρ b)ᶜ ⊆ ⋃ A ∈ F,
      {x | c A < score (subGram A T) (fun i => x i)} := by
    intro x hx
    simp only [scoreEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨A, hA, h⟩ := hx
    simp only [Set.mem_iUnion]
    refine ⟨A, by simp [hF, hA], ?_⟩
    simp only [Set.mem_ofPred_eq, hc]
    convert h
  have hone : ∀ A ∈ F, tiltLaw T {x | c A < score (subGram A T) (fun i => x i)} ≤
      ENNReal.ofReal (((d : ℝ) ^ (M + 1))⁻¹) := by
    intro A hA
    have hA2 : 2 ≤ A.card := by simpa [hF] using hA
    have hAk : A.card ≤ k := by simpa using A.card_le_univ
    have hA2' : (2 : ℝ) ≤ A.card := by exact_mod_cast hA2
    have hAk' : (A.card : ℝ) ≤ k := by exact_mod_cast hAk
    have hs : MeasurableSet {y : {i // i ∈ A} → Fin d → ℝ | c A < score (subGram A T) y} :=
      measurableSet_lt measurable_const (by fun_prop)
    have h1 : tiltLaw T {x | c A < score (subGram A T) (fun i => x i)} =
        tiltLaw (subGram A T) {y | c A < score (subGram A T) y} := by
      rw [← map_restrict_tiltLaw hT A, Measure.map_apply (by fun_prop) hs]
      rfl
    have huA : UnitBlocks (subGram A T) := fun i s t => hu i s t
    have hcard : (Fintype.card {i // i ∈ A} : ℝ) = A.card := by simp
    rw [h1]
    refine (tiltLaw_score_tail (posDef_subGram hT A) huA hb0 (by
      rw [hcard]; exact (mul_le_mul_of_nonneg_left hAk' hb0).trans hbk) (c A)).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : (((d : ℝ) ^ (M + 1))⁻¹) = Real.exp (-((M + 1) * Real.log d)) := by
      rw [Real.exp_neg, show ((M : ℝ) + 1) * Real.log d = ((M + 1 : ℕ) : ℝ) * Real.log d by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log hd0]
    rw [h2, hcard]
    refine Real.exp_le_exp.2 ?_
    set L := -Real.log (subGram A T).det / 2 with hL
    have h3 : L ≤ d * ((A.card - 1) * (ρ - ((k : ℝ) ^ 3 + M + 2) * b)) := by
      have h := hρ A hA2
      rw [show -Real.log (subGram A T).det / (2 * d) = L / d by rw [hL]; field_simp,
        div_le_iff₀ hd0] at h
      linarith
    have h4 : d * b * ((k : ℝ) ^ 3 + M + 1) ≤ c A - L := by
      have h5 : 0 ≤ d * b * (((A.card : ℝ) - 2) * ((k : ℝ) ^ 3 + M + 2)) := by
        have : (0 : ℝ) ≤ (A.card : ℝ) - 2 := by linarith
        positivity
      simp only [hc]
      nlinarith
    have h6 : (A.card : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := by gcongr
    have h7 : b * (d * b * ((k : ℝ) ^ 3 + M + 1)) ≤ b * (c A - L) :=
      mul_le_mul_of_nonneg_left h4 hb0
    have h8 : b * (d * b * ((k : ℝ) ^ 3 + M + 1)) = Real.log d * ((k : ℝ) ^ 3 + M + 1) := by
      rw [← hb2]; ring
    have h9 : (b * A.card) ^ 2 * (A.card * d) = Real.log d * (A.card : ℝ) ^ 3 := by
      rw [← hb2]; ring
    rw [h9]
    rw [h8] at h7
    nlinarith [mul_le_mul_of_nonneg_left h6 hlog]
  calc tiltLaw T (scoreEvent T ρ b)ᶜ
      ≤ ∑ A ∈ F, tiltLaw T {x | c A < score (subGram A T) (fun i => x i)} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _A ∈ F, ENNReal.ofReal (((d : ℝ) ^ (M + 1))⁻¹) := Finset.sum_le_sum hone
    _ ≤ (2 ^ k : ℕ) * ENNReal.ofReal (((d : ℝ) ^ (M + 1))⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_left ?_ _
        have : F.card ≤ 2 ^ k := by
          refine (Finset.card_le_univ F).trans ?_
          simp
        exact_mod_cast this
    _ ≤ ENNReal.ofReal (((d : ℝ) ^ M)⁻¹) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : ((2 ^ k : ℕ) : ℝ) ≤ d := by exact_mod_cast hdk
        calc ((2 ^ k : ℕ) : ℝ) * ((d : ℝ) ^ (M + 1))⁻¹ ≤ d * ((d : ℝ) ^ (M + 1))⁻¹ := by gcongr
          _ = ((d : ℝ) ^ M)⁻¹ := by rw [pow_succ]; field_simp

end SharpLossBarrierAveragingAnyFixedNumberJointly
