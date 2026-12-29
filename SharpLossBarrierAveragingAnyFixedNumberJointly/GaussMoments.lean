/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussTilt

/-!
# Second moments under the truncated likelihood

Under the weight `W°` the blocks have cross covariances close to those of `T`. Section 3 of the
written proof uses this to replace the moment matrix of the matched rows by `T`. The last theorem
collects the three properties of `W°`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory Matrix

/-- Reading a real moment from an extended one, needed because the moments in the radial lemma are
stated for extended integrals. -/
theorem integrable_and_integral_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hc h

/-- The Cauchy–Schwarz inequality in the form used for the radial replacement in Section 3. -/
theorem integral_abs_mul_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal (α ^ 2))
    (h2 : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ ≤ ENNReal.ofReal (β ^ 2)) :
    Integrable (fun x => |f x * g x|) μ ∧ ∫ x, |f x * g x| ∂μ ≤ α * β := by
  obtain ⟨hi1, hI1⟩ := integrable_and_integral_le (hf.pow_const 2) (fun x => sq_nonneg _)
    (sq_nonneg α) h1
  obtain ⟨hi2, hI2⟩ := integrable_and_integral_le (hg.pow_const 2) (fun x => sq_nonneg _)
    (sq_nonneg β) h2
  have hfL : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi1
  have hgL : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hi2
  have hint : Integrable (fun x => |f x * g x|) μ := (hfL.integrable_mul hgL).abs
  refine ⟨hint, ?_⟩
  have hzero : ∀ {p : Ω → ℝ}, Integrable (fun x => p x ^ 2) μ → ∫ x, p x ^ 2 ∂μ ≤ 0 →
      ∀ᵐ x ∂μ, p x = 0 := by
    intro p hp h
    have h3 := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (p x)) hp).1
      (le_antisymm h (integral_nonneg fun x => sq_nonneg _))
    filter_upwards [h3] with x hx
    exact pow_eq_zero_iff (two_ne_zero) |>.1 hx
  rcases hα.eq_or_lt with rfl | hα'
  · have h3 := hzero hi1 (by simpa using hI1)
    have h4 : ∫ x, |f x * g x| ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
        filter_upwards [h3] with x hx; simp [hx])]
      simp
    rw [h4]; simp
  rcases hβ.eq_or_lt with rfl | hβ'
  · have h3 := hzero hi2 (by simpa using hI2)
    have h4 : ∫ x, |f x * g x| ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
        filter_upwards [h3] with x hx; simp [hx])]
      simp
    rw [h4]; simp
  have h5 : ∀ x, |f x * g x| ≤ β / (2 * α) * f x ^ 2 + α / (2 * β) * g x ^ 2 := by
    intro x
    have h6 : β / (2 * α) * f x ^ 2 + α / (2 * β) * g x ^ 2 - |f x * g x| =
        (β * |f x| - α * |g x|) ^ 2 / (2 * α * β) := by
      rw [abs_mul, ← sq_abs (f x), ← sq_abs (g x)]
      field_simp
      ring
    have h7 : 0 ≤ (β * |f x| - α * |g x|) ^ 2 / (2 * α * β) := by positivity
    linarith
  calc ∫ x, |f x * g x| ∂μ
      ≤ ∫ x, (β / (2 * α) * f x ^ 2 + α / (2 * β) * g x ^ 2) ∂μ :=
        integral_mono hint ((hi1.const_mul _).add (hi2.const_mul _)) h5
    _ = β / (2 * α) * ∫ x, f x ^ 2 ∂μ + α / (2 * β) * ∫ x, g x ^ 2 ∂μ := by
        rw [integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ β / (2 * α) * α ^ 2 + α / (2 * β) * β ^ 2 := by gcongr
    _ = α * β := by field_simp; ring

/-- A linear functional on the sphere is at most `√d` times the length of the functional. Off the
cutoff event this crude bound is enough. -/
theorem abs_linear_toSphere_le {d : ℕ} (u g : Fin d → ℝ) :
    |∑ s, u s * toSphere g s| ≤ Real.sqrt d * Real.sqrt (∑ s, u s ^ 2) := by
  have h1 : ∑ s, toSphere g s ^ 2 ≤ d := by
    unfold toSphere
    simp_rw [mul_pow, div_pow]
    rw [← Finset.mul_sum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg d)]
    by_cases h : ∑ t, g t ^ 2 = 0
    · rw [h]; simp
    · rw [div_mul_cancel₀ _ h]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (toSphere g)
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.abs_le_sqrt (h2.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The product of spheres weighted by `W°` is the image of `E_T` on the cutoff event under the
projection to the spheres. This turns moments under `W°` into Gaussian moments. -/
theorem withDensity_sphereTilt {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (hd : 1 ≤ d)
    (T : Matrix (κ × Fin d) (κ × Fin d) ℝ) (ρ b : ℝ) :
    (Measure.pi fun _ : κ => sphereLaw d).withDensity (sphereTilt T ρ b) =
      Measure.map toSpheres ((tiltLaw T).restrict (scoreEvent T ρ b)) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_sphereTilt T ρ b) hF,
    lintegral_map hF measurable_toSpheres, ← lintegral_mul_sphereTilt hd T ρ b F hF]
  exact lintegral_congr fun z => mul_comm _ _

/-- Moments under `W°` as moments under `E_T` on the cutoff event. -/
theorem integral_mul_sphereTilt {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (ρ b : ℝ)
    (f : (κ → Fin d → ℝ) → ℝ) (hf : Measurable f) :
    ∫ z, f z * (sphereTilt T ρ b z).toReal ∂(Measure.pi fun _ : κ => sphereLaw d) =
      ∫ x in scoreEvent T ρ b, f (toSpheres x) ∂tiltLaw T := by
  have := isProbabilityMeasure_tiltLaw hT
  have hfin : ∀ᵐ z ∂(Measure.pi fun _ : κ => sphereLaw d), sphereTilt T ρ b z < ⊤ := by
    refine ae_lt_top (measurable_sphereTilt T ρ b) ?_
    rw [lintegral_sphereTilt hd]
    exact measure_ne_top _ _
  have h := integral_withDensity_eq_integral_toReal_smul (measurable_sphereTilt T ρ b) hfin f
  rw [withDensity_sphereTilt hd, integral_map measurable_toSpheres.aemeasurable
    hf.aestronglyMeasurable] at h
  rw [h]
  exact integral_congr_ae (.of_forall fun z => by simp [mul_comm])

/-- The second moment estimate of Section 3: the cross moments of the blocks under `W°` differ from
those of `T` by the mass cut off and by the radial fluctuation. -/
theorem abs_moment_sub_le {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (κ × Fin d) (κ × Fin d) ℝ} (hT : T.PosDef) (hu : UnitBlocks T) (ρ b : ℝ)
    (htail : tiltLaw T (scoreEvent T ρ b)ᶜ ≤ ENNReal.ofReal (((d : ℝ) ^ 2)⁻¹))
    (i l : κ) (x y : Fin d → ℝ) :
    |∫ z, (∑ s, x s * z i s) * (∑ t, y t * z l t) * (sphereTilt T ρ b z).toReal
          ∂(Measure.pi fun _ : κ => sphereLaw d) - ∑ s, ∑ t, x s * T (i, s) (l, t) * y t| ≤
      (2 * Real.sqrt fourthMoment + 1) / Real.sqrt d * Real.sqrt (∑ s, x s ^ 2) *
        Real.sqrt (∑ t, y t ^ 2) := by
  have hP := isProbabilityMeasure_tiltLaw hT
  have hd0 : (0 : ℝ) < d := by positivity
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hE := measurableSet_scoreEvent T ρ b
  set P := tiltLaw T with hPdef
  set E := scoreEvent T ρ b with hEdef
  set p := Real.sqrt (∑ s, x s ^ 2) with hp
  set q := Real.sqrt (∑ t, y t ^ 2) with hq
  set η := Real.sqrt fourthMoment / Real.sqrt d with hη
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hη0 : 0 ≤ η := by positivity
  set a : (Fin d → ℝ) → (Fin d → ℝ) → ℝ := fun u g => ∑ s, u s * g s with ha
  have ham : ∀ u, Measurable (a u) := by intro u; simp only [ha]; fun_prop
  -- moments of one block
  have hblock : ∀ (j : κ) (h : (Fin d → ℝ) → ℝ), Measurable h →
      ∫⁻ z, ENNReal.ofReal (h (z j) ^ 2) ∂P = ∫⁻ g, ENNReal.ofReal (h g ^ 2) ∂normalLaw d := by
    intro j h hh
    rw [← map_block_tiltLaw hT hu j, lintegral_map (by fun_prop) (by fun_prop)]
  have hsum : ∀ u : Fin d → ℝ, Real.sqrt (∑ s, u s ^ 2) ^ 2 = ∑ s, u s ^ 2 := fun u =>
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hm1 : ∀ (j : κ) (u : Fin d → ℝ), ∫⁻ z, ENNReal.ofReal (a u (z j) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.sqrt (∑ s, u s ^ 2) ^ 2) := by
    intro j u
    rw [hblock j _ (ham u), hsum]
    exact (lintegral_normalLaw_linear_sq u).le
  have hm2 : ∀ (j : κ) (u : Fin d → ℝ), ∫⁻ z, ENNReal.ofReal (a u (toSphere (z j)) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.sqrt (∑ s, u s ^ 2) ^ 2) := by
    intro j u
    rw [hblock j (fun g => a u (toSphere g)) ((ham u).comp measurable_toSphere), hsum,
      ← lintegral_sphereLaw_linear_sq hd u, sphereLaw,
      lintegral_map (by fun_prop) measurable_toSphere]
  have hm3 : ∀ (j : κ) (u : Fin d → ℝ),
      ∫⁻ z, ENNReal.ofReal ((a u (toSphere (z j)) - a u (z j)) ^ 2) ∂P ≤
        ENNReal.ofReal ((η * Real.sqrt (∑ s, u s ^ 2)) ^ 2) := by
    intro j u
    rw [hblock j (fun g => a u (toSphere g) - a u g)
      (((ham u).comp measurable_toSphere).sub (ham u)), mul_pow, hsum, hη, div_pow,
      Real.sq_sqrt fourthMoment_nonneg, Real.sq_sqrt hd0.le]
    exact lintegral_toSphere_sub_sq_le hd u
  have hmj : ∀ (j : κ) (u : Fin d → ℝ), Measurable fun z : κ → Fin d → ℝ => a u (z j) :=
    fun j u => (ham u).comp (measurable_pi_apply j)
  have hmj' : ∀ (j : κ) (u : Fin d → ℝ),
      Measurable fun z : κ → Fin d → ℝ => a u (toSphere (z j)) :=
    fun j u => (ham u).comp (measurable_toSphere.comp (measurable_pi_apply j))
  obtain ⟨i1, e1⟩ := integral_abs_mul_le ((hmj' i x).sub (hmj i x)) (hmj' l y)
    (mul_nonneg hη0 hp0) hq0 (hm3 i x) (hm2 l y)
  obtain ⟨i2, e2⟩ := integral_abs_mul_le (hmj i x) ((hmj' l y).sub (hmj l y))
    hp0 (mul_nonneg hη0 hq0) (hm1 i x) (hm3 l y)
  simp only [Pi.sub_apply] at i1 e1 i2 e2
  obtain ⟨i3, -⟩ := integral_abs_mul_le (hmj i x) (hmj l y) hp0 hq0 (hm1 i x) (hm1 l y)
  obtain ⟨i4, -⟩ := integral_abs_mul_le (hmj' i x) (hmj' l y) hp0 hq0 (hm2 i x) (hm2 l y)
  set f : (κ → Fin d → ℝ) → ℝ := fun z => a x (z i) * a y (z l) with hf
  set f' : (κ → Fin d → ℝ) → ℝ := fun z => a x (toSphere (z i)) * a y (toSphere (z l)) with hf'
  have hfi : Integrable f P :=
    (integrable_norm_iff ((hmj i x).mul (hmj l y)).aestronglyMeasurable).1 i3
  have hfi' : Integrable f' P :=
    (integrable_norm_iff ((hmj' i x).mul (hmj' l y)).aestronglyMeasurable).1 i4
  have hmain : ∫ z, (∑ s, x s * z i s) * (∑ t, y t * z l t) * (sphereTilt T ρ b z).toReal
      ∂(Measure.pi fun _ : κ => sphereLaw d) = ∫ z in E, f' z ∂P :=
    integral_mul_sphereTilt hd hT ρ b f ((hmj i x).mul (hmj l y))
  have hcov : ∑ s, ∑ t, x s * T (i, s) (l, t) * y t = ∫ z, f z ∂P :=
    (integral_tiltLaw_mul hT i l x y).symm
  have hsplit : ∫ z in E, f' z ∂P = ∫ z, f' z ∂P - ∫ z in Eᶜ, f' z ∂P := by
    rw [← integral_add_compl hE hfi']; ring
  have hcut : |∫ z in Eᶜ, f' z ∂P| ≤ p * q / Real.sqrt d := by
    have h1 : ∀ z ∈ Eᶜ, ‖f' z‖ ≤ d * p * q := by
      intro z _
      rw [Real.norm_eq_abs, hf', abs_mul]
      calc _ ≤ (Real.sqrt d * p) * (Real.sqrt d * q) :=
            mul_le_mul (abs_linear_toSphere_le x (z i)) (abs_linear_toSphere_le y (z l))
              (abs_nonneg _) (by positivity)
        _ = (Real.sqrt d * Real.sqrt d) * p * q := by ring
        _ = d * p * q := by rw [Real.mul_self_sqrt hd0.le]
    have h2 := norm_setIntegral_le_of_norm_le_const (measure_lt_top P Eᶜ) h1
    have h3 : P.real Eᶜ ≤ ((d : ℝ) ^ 2)⁻¹ := ENNReal.toReal_le_of_le_ofReal (by positivity) htail
    have h4 : Real.sqrt d ≤ d := by
      rw [Real.sqrt_le_left hd0.le]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    calc |∫ z in Eᶜ, f' z ∂P| ≤ d * p * q * P.real Eᶜ := h2
      _ ≤ d * p * q * ((d : ℝ) ^ 2)⁻¹ := by gcongr
      _ = p * q / d := by field_simp
      _ ≤ p * q / Real.sqrt d := by gcongr
  have hrad : |∫ z, f' z ∂P - ∫ z, f z ∂P| ≤ 2 * η * p * q := by
    rw [← integral_sub hfi' hfi]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |f' z - f z| ∂P
        ≤ ∫ z, (|(a x (toSphere (z i)) - a x (z i)) * a y (toSphere (z l))| +
            |a x (z i) * (a y (toSphere (z l)) - a y (z l))|) ∂P := by
          refine integral_mono (hfi'.sub hfi).abs (i1.add i2) fun z => ?_
          refine le_trans (le_of_eq ?_) (abs_add_le _ _)
          simp only [hf, hf']
          congr 1; ring
      _ ≤ η * p * q + p * (η * q) := by
          rw [integral_add i1 i2]; exact add_le_add e1 e2
      _ = 2 * η * p * q := by ring
  rw [hmain, hcov, hsplit]
  calc |∫ z, f' z ∂P - ∫ z in Eᶜ, f' z ∂P - ∫ z, f z ∂P|
      = |(∫ z, f' z ∂P - ∫ z, f z ∂P) - ∫ z in Eᶜ, f' z ∂P| := by congr 1; ring
    _ ≤ 2 * η * p * q + p * q / Real.sqrt d := (abs_sub _ _).trans (add_le_add hrad hcut)
    _ = _ := by rw [hη]; ring

/-- The scale `√(log d / d)` tends to zero, so the tail bound applies for all large `d`. -/
theorem exists_scale_le (k : ℕ) : ∃ d₀ : ℕ, ∀ d ≥ d₀,
    Real.sqrt (Real.log d / d) * k ≤ 1 / 2 := by
  have h1 : Filter.Tendsto (fun d : ℕ => Real.log d / d) Filter.atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun d : ℕ => Real.sqrt (Real.log d / d) * k) Filter.atTop
      (nhds 0) := by
    have := (h1.sqrt).mul_const (k : ℝ)
    simpa using this
  exact Filter.eventually_atTop.1 (h2.eventually (ge_mem_nhds (by norm_num)))

/-- The truncated likelihood `W°` of Section 3 with the three properties used later. Its mean is at
least `1 - d^(-N)` and at most one. Given the blocks in `A` its conditional mean obeys (7). Its
cross moments are those of `T` up to `O(d^(-1/2))`. Here `b = √(log d / d)`. -/
theorem exists_tilt (k N : ℕ) : ∃ (D C : ℝ) (d₀ : ℕ), 0 < D ∧ 0 < C ∧ ∀ d ≥ d₀, ∀ ρ : ℝ,
    ∀ T : Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ, T.PosDef → UnitBlocks T →
      (∀ A : Finset (Fin k), 2 ≤ A.card → -Real.log (subGram A T).det / (2 * d) ≤
        (A.card - 1) * (ρ - D * Real.sqrt (Real.log d / d))) →
      ∃ W : (Fin k → Fin d → ℝ) → ENNReal, Measurable W ∧
        ENNReal.ofReal (1 - ((d : ℝ) ^ N)⁻¹) ≤
          ∫⁻ z, W z ∂(Measure.pi fun _ : Fin k => sphereLaw d) ∧
        ∫⁻ z, W z ∂(Measure.pi fun _ : Fin k => sphereLaw d) ≤ 1 ∧
        (∀ A : Finset (Fin k), A.Nonempty →
          ∀ φ : ({i // i ∈ A} → Fin d → ℝ) → ENNReal, Measurable φ →
            ∫⁻ z, φ (fun i => z i) * W z ∂(Measure.pi fun _ : Fin k => sphereLaw d) ≤
              (if A.card = 1 then 1 else ENNReal.ofReal (Real.exp
                (d * ((A.card - 1) * ρ - Real.sqrt (Real.log d / d))))) *
                ∫⁻ y, φ y ∂(Measure.pi fun _ : {i // i ∈ A} => sphereLaw d)) ∧
        ∀ (i l : Fin k) (x y : Fin d → ℝ),
          |∫ z, (∑ s, x s * z i s) * (∑ t, y t * z l t) * (W z).toReal
                ∂(Measure.pi fun _ : Fin k => sphereLaw d) -
              ∑ s, ∑ t, x s * T (i, s) (l, t) * y t| ≤
            C / Real.sqrt d * Real.sqrt (∑ s, x s ^ 2) * Real.sqrt (∑ t, y t ^ 2) := by
  obtain ⟨d₁, hd₁⟩ := exists_scale_le k
  refine ⟨(k : ℝ) ^ 3 + (N + 2 : ℕ) + 2, 2 * Real.sqrt fourthMoment + 1, max d₁ (2 ^ k),
    by positivity, by positivity, ?_⟩
  intro d hd ρ T hT hu hρ
  have hdk : 2 ^ k ≤ d := (le_max_right _ _).trans hd
  have hd1 : 1 ≤ d := Nat.one_le_two_pow.trans hdk
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hP := isProbabilityMeasure_tiltLaw hT
  set b := Real.sqrt (Real.log d / d) with hb
  have htail := tiltLaw_compl_scoreEvent_le (M := N + 2) hd1 hdk
    (hd₁ d ((le_max_left _ _).trans hd)) hT hu hρ
  refine ⟨sphereTilt T ρ b, measurable_sphereTilt T ρ b, ?_, ?_, ?_, ?_⟩
  · rw [lintegral_sphereTilt hd1, ← compl_compl (scoreEvent T ρ b),
      prob_compl_eq_one_sub (measurableSet_scoreEvent T ρ b).compl,
      ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    refine tsub_le_tsub_left (htail.trans (ENNReal.ofReal_le_ofReal ?_)) _
    gcongr
    omega
  · rw [lintegral_sphereTilt hd1]
    exact prob_le_one
  · exact fun A hA φ hφ => lintegral_marginal_sphereTilt_le hd1 hT hu ρ b A hA φ hφ
  · intro i l x y
    refine abs_moment_sub_le hd1 hT hu ρ b (htail.trans (ENNReal.ofReal_le_ofReal ?_)) i l x y
    gcongr
    omega

end SharpLossBarrierAveragingAnyFixedNumberJointly
