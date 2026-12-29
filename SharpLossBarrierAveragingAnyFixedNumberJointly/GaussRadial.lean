/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SharpLossBarrierAveragingAnyFixedNumberJointly.GaussHaar

/-!
# The radial lemma

A normal vector is close to its projection to the sphere. Sections 1 and 3 of the written proof
use the first two moments of the scaled radius.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory ProbabilityTheory

/-- The fourth moment of a standard normal. Only its finiteness is used: it enters the constants
in the moments of the radius. -/
def fourthMoment : ℝ := ∫ y, y ^ 4 ∂gaussianReal 0 1

/-- The fourth moment is a nonnegative constant. -/
theorem fourthMoment_nonneg : 0 ≤ fourthMoment :=
  integral_nonneg fun y => by positivity

/-- One coordinate of a normal block has a second moment, needed for the mean square radius. -/
theorem integrable_normalLaw_coord_sq {d : ℕ} (t : Fin d) :
    Integrable (fun g : Fin d → ℝ => g t ^ 2) (normalLaw d) :=
  (memLp_coord (ι := Fin d) t 2 (by simp)).integrable_sq

/-- Products of squared coordinates are integrable, needed to expand the fourth moment of the
length. -/
theorem integrable_sq_mul_sq {d : ℕ} (s t : Fin d) :
    Integrable (fun g : Fin d → ℝ => g s ^ 2 * g t ^ 2) (normalLaw d) := by
  have h4 : ∀ s : Fin d, MemLp (fun g : Fin d → ℝ => g s ^ 2) 2 (normalLaw d) := by
    intro s
    rw [memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))]
    have := (memLp_coord (ι := Fin d) s 4 (by simp)).integrable_norm_pow (by norm_num)
    refine this.congr (.of_forall fun g => ?_)
    simp only [Real.norm_eq_abs]
    rw [← pow_mul]
    exact (by decide : Even 4).pow_abs _
  exact (h4 s).integrable_mul (h4 t)

/-- Only diagonal terms contribute above the baseline `d²` to the fourth moment of the length. -/
theorem integral_sq_mul_sq_le {d : ℕ} (s t : Fin d) :
    ∫ g, g s ^ 2 * g t ^ 2 ∂normalLaw d ≤ 1 + if s = t then fourthMoment else 0 := by
  split_ifs with h
  · subst h
    have : ∫ g, g s ^ 2 * g s ^ 2 ∂normalLaw d = fourthMoment := by
      have := integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := s)
        (f := fun y : ℝ => y ^ 4) (by fun_prop)
      rw [fourthMoment, ← this]
      exact integral_congr_ae (.of_forall fun g => by ring)
    linarith
  · have hp : ∀ g : Fin d → ℝ, g s ^ 2 * g t ^ 2 =
        ∏ l, (if l = s ∨ l = t then g l ^ 2 else 1) := by
      intro g
      rw [← Finset.prod_filter, show (Finset.univ.filter fun l => l = s ∨ l = t) = {s, t} by
        ext l; simp, Finset.prod_pair h]
    have h2 : ∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1 = 1 := by
      have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_of_integral_eq_zero (by fun_prop) integral_id_gaussianReal] at this
      simpa using this
    simp_rw [hp]
    rw [normalLaw, integral_fintype_prod_eq_prod
      (f := fun l (y : ℝ) => if l = s ∨ l = t then y ^ 2 else 1)]
    refine le_of_eq ?_
    rw [add_zero]
    refine Finset.prod_eq_one fun l _ => ?_
    split_ifs
    · exact h2
    · simp

/-- The scaled radius is nonnegative. -/
theorem radius_nonneg {d : ℕ} (g : Fin d → ℝ) : 0 ≤ radius g := by
  unfold radius; positivity

/-- The square of the scaled radius is the normalized square length. -/
theorem radius_sq {d : ℕ} (g : Fin d → ℝ) : radius g ^ 2 = (∑ t, g t ^ 2) / d := by
  rw [radius, div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg d)]

/-- The squared radius is integrable, needed for the moments below. -/
theorem integrable_radius_sq (d : ℕ) :
    Integrable (fun g : Fin d → ℝ => radius g ^ 2) (normalLaw d) := by
  simp_rw [radius_sq]
  refine (integrable_finsetSum _ fun t _ => ?_).div_const _
  exact integrable_normalLaw_coord_sq t

/-- `E R² = 1` for the scaled radius `R` of Section 1. -/
theorem integral_radius_sq {d : ℕ} (hd : 1 ≤ d) : ∫ g, radius g ^ 2 ∂normalLaw d = 1 := by
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp_rw [radius_sq]
  rw [integral_div, integral_finsetSum _ fun t _ =>
    integrable_normalLaw_coord_sq t]
  have : ∀ t : Fin d, ∫ g : Fin d → ℝ, g t ^ 2 ∂normalLaw d = 1 := by
    intro t
    have := integral_coord_mul (ι := Fin d) t t
    simp only [ite_true] at this
    rw [← this]
    change _ = ∫ x : Fin d → ℝ, x t * x t ∂normalLaw d
    exact integral_congr_ae (.of_forall fun g => sq _)
  simp [this, hd']

/-- The scaled radius is integrable. -/
theorem integrable_radius (d : ℕ) : Integrable (fun g : Fin d → ℝ => radius g) (normalLaw d) := by
  have : MemLp (fun g : Fin d → ℝ => radius g) 2 (normalLaw d) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_radius_sq d)
  exact this.integrable (by norm_num)

/-- The fourth power of the radius is integrable, needed for its bound. -/
theorem integrable_radius_four (d : ℕ) :
    Integrable (fun g : Fin d → ℝ => radius g ^ 4) (normalLaw d) := by
  have : ∀ g : Fin d → ℝ, radius g ^ 4 = (∑ s, ∑ t, g s ^ 2 * g t ^ 2) / (d : ℝ) ^ 2 := by
    intro g
    rw [show radius g ^ 4 = (radius g ^ 2) ^ 2 by ring, radius_sq, div_pow, sq (∑ t, g t ^ 2),
      Finset.sum_mul_sum]
  simp_rw [this]
  exact (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    integrable_sq_mul_sq s t).div_const _

/-- The bound `E R⁴ ≤ 1 + O(1/d)` for the scaled radius. -/
theorem integral_radius_four_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ g, radius g ^ 4 ∂normalLaw d ≤ 1 + fourthMoment / d := by
  have hd' : (0 : ℝ) < d := by positivity
  have : ∀ g : Fin d → ℝ, radius g ^ 4 = (∑ s, ∑ t, g s ^ 2 * g t ^ 2) / (d : ℝ) ^ 2 := by
    intro g
    rw [show radius g ^ 4 = (radius g ^ 2) ^ 2 by ring, radius_sq, div_pow, sq (∑ t, g t ^ 2),
      Finset.sum_mul_sum]
  simp_rw [this]
  rw [integral_div, integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    integrable_sq_mul_sq s t, div_le_iff₀ (by positivity)]
  calc ∑ s : Fin d, ∫ g, ∑ t, g s ^ 2 * g t ^ 2 ∂normalLaw d
      ≤ ∑ s : Fin d, ∑ t : Fin d, (1 + if s = t then fourthMoment else 0) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [integral_finsetSum _ fun t _ => integrable_sq_mul_sq s t]
        exact Finset.sum_le_sum fun t _ => integral_sq_mul_sq_le s t
    _ = (1 + fourthMoment / d) * (d : ℝ) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true, nsmul_eq_mul]
        field_simp

/-- The lower bound for the mean radius, from `r ≥ (3 r² - r⁴) / 2` for `r ≥ 0`. -/
theorem integral_radius_ge {d : ℕ} (hd : 1 ≤ d) :
    1 - fourthMoment / (2 * d) ≤ ∫ g, radius g ∂normalLaw d := by
  have h1 : ∫ g, (3 * radius g ^ 2 - radius g ^ 4) / 2 ∂normalLaw d ≤
      ∫ g, radius g ∂normalLaw d := by
    refine integral_mono ((((integrable_radius_sq d).const_mul 3).sub
      (integrable_radius_four d)).div_const 2) (integrable_radius d) fun g => ?_
    have := radius_nonneg g
    have h : 0 ≤ radius g * (radius g - 1) ^ 2 * (radius g + 2) := by positivity
    simp only
    nlinarith [h]
  rw [integral_div, integral_sub ((integrable_radius_sq d).const_mul 3)
    (integrable_radius_four d), integral_const_mul, integral_radius_sq hd] at h1
  have h2 := integral_radius_four_le hd
  have h3 : fourthMoment / (2 * d) = fourthMoment / d / 2 := by rw [div_div, mul_comm]
  rw [h3]
  linarith

/-- The mean radius is at most one. -/
theorem integral_radius_le {d : ℕ} (hd : 1 ≤ d) : ∫ g, radius g ∂normalLaw d ≤ 1 := by
  have h1 : ∫ g, radius g ∂normalLaw d ≤ ∫ g, (1 + radius g ^ 2) / 2 ∂normalLaw d := by
    refine integral_mono (integrable_radius d)
      (((integrable_const 1).add (integrable_radius_sq d)).div_const 2) fun g => ?_
    simp only
    nlinarith [sq_nonneg (radius g - 1)]
  rw [integral_div, integral_add (integrable_const 1) (integrable_radius_sq d),
    integral_radius_sq hd] at h1
  simpa using h1

/-- The radial fluctuation `E (1 - R)² = O(1/d)` used in Section 3. -/
theorem integral_one_sub_radius_sq_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ g, (1 - radius g) ^ 2 ∂normalLaw d ≤ fourthMoment / d := by
  have h : ∀ g : Fin d → ℝ, (1 - radius g) ^ 2 = 1 - 2 * radius g + radius g ^ 2 := by
    intro g; ring
  simp_rw [h]
  rw [integral_add (f := fun g : Fin d → ℝ => 1 - 2 * radius g)
    ((integrable_const 1).sub ((integrable_radius d).const_mul 2))
    (integrable_radius_sq d), integral_sub (integrable_const 1)
    ((integrable_radius d).const_mul 2), integral_const_mul, integral_radius_sq hd]
  have h1 := integral_radius_ge hd
  have h3 : fourthMoment / (2 * d) = fourthMoment / d / 2 := by rw [div_div, mul_comm]
  rw [h3] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

/-- A positive multiple of a point of the sphere projects back to that point. -/
theorem toSphere_mul_sphere {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) (z : Fin d → ℝ)
    (hz : ∑ t, z t ^ 2 = d) : toSphere (fun s => c * z s) = z := by
  have hd' : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  ext s
  unfold toSphere
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, hz, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  field_simp

/-- The radius of a normal vector is almost surely positive. -/
theorem ae_radius_pos {d : ℕ} (hd : 1 ≤ d) : ∀ᵐ g ∂normalLaw d, 0 < radius g := by
  filter_upwards [ae_sq_pos hd] with g hg
  have hd' : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  exact div_pos (Real.sqrt_pos.2 hg) hd'

/-- The polar form for one block. -/
theorem lintegral_normalLaw_polar {d : ℕ} (hd : 1 ≤ d) (F : (Fin d → ℝ) → ENNReal)
    (hF : Measurable F) :
    ∫⁻ g, F g ∂normalLaw d =
      ∫⁻ g, ∫⁻ z, F (fun s => radius g * z s) ∂sphereLaw d ∂normalLaw d := by
  conv_lhs => rw [← map_radius_mul hd]
  rw [lintegral_map hF (by fun_prop), lintegral_prod _ (Measurable.aemeasurable (by fun_prop))]

/-- The second moment of a linear functional of a normal vector, as an extended number. -/
theorem lintegral_normalLaw_linear_sq {d : ℕ} (u : Fin d → ℝ) :
    ∫⁻ g, ENNReal.ofReal ((∑ s, u s * g s) ^ 2) ∂normalLaw d =
      ENNReal.ofReal (∑ s, u s ^ 2) := by
  have h := integral_linear_mul (ι := Fin d) u u
  have hi : Integrable (fun g : Fin d → ℝ => (∑ s, u s * g s) ^ 2) (normalLaw d) :=
    (memLp_linear (ι := Fin d) u).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun g => sq_nonneg _)]
  congr 1
  simp only [sq]
  exact h

/-- Second moments factor into a radial and a spherical part. -/
theorem lintegral_radius_mul_linear {d : ℕ} (φ : ℝ → ℝ) (hφ : Measurable φ)
    (u : Fin d → ℝ) :
    ∫⁻ g, ∫⁻ z, ENNReal.ofReal ((φ (radius g) * ∑ s, u s * z s) ^ 2) ∂sphereLaw d ∂normalLaw d =
      (∫⁻ g, ENNReal.ofReal (φ (radius g) ^ 2) ∂normalLaw d) *
        ∫⁻ z, ENNReal.ofReal ((∑ s, u s * z s) ^ 2) ∂sphereLaw d := by
  rw [← lintegral_mul_const _ (by fun_prop)]
  refine lintegral_congr fun g => ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun z => ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]

/-- The sphere is isotropic, so linear functionals have the second moments of the normal law. -/
theorem lintegral_sphereLaw_linear_sq {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℝ) :
    ∫⁻ z, ENNReal.ofReal ((∑ s, u s * z s) ^ 2) ∂sphereLaw d = ENNReal.ofReal (∑ s, u s ^ 2) := by
  have h1 := lintegral_radius_mul_linear (d := d) (fun r => r) measurable_id u
  have h2 : ∫⁻ g : Fin d → ℝ, ENNReal.ofReal (radius g ^ 2) ∂normalLaw d = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_radius_sq d)
      (.of_forall fun g => sq_nonneg _), integral_radius_sq hd, ENNReal.ofReal_one]
  rw [h2, one_mul] at h1
  rw [← h1, ← lintegral_normalLaw_linear_sq]
  symm
  rw [lintegral_normalLaw_polar hd (fun g => ENNReal.ofReal ((∑ s, u s * g s) ^ 2))
    (by fun_prop)]
  refine lintegral_congr fun g => lintegral_congr fun z => ?_
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- The radial replacement of Section 3: projecting a normal vector to the sphere changes a linear
functional by `O(d^(-1/2))` in mean square. -/
theorem lintegral_toSphere_sub_sq_le {d : ℕ} (hd : 1 ≤ d) (u : Fin d → ℝ) :
    ∫⁻ g, ENNReal.ofReal ((∑ s, u s * toSphere g s - ∑ s, u s * g s) ^ 2) ∂normalLaw d ≤
      ENNReal.ofReal (fourthMoment / d * ∑ s, u s ^ 2) := by
  rw [lintegral_normalLaw_polar hd _ (by fun_prop)]
  have h1 : ∫⁻ g, ∫⁻ z, ENNReal.ofReal ((∑ s, u s * toSphere (fun s => radius g * z s) s -
        ∑ s, u s * (radius g * z s)) ^ 2) ∂sphereLaw d ∂normalLaw d =
      ∫⁻ g, ∫⁻ z, ENNReal.ofReal (((1 - radius g) * ∑ s, u s * z s) ^ 2)
        ∂sphereLaw d ∂normalLaw d := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_radius_pos hd] with g hg
    refine lintegral_congr_ae ?_
    filter_upwards [sphere_norm hd] with z hz
    rw [toSphere_mul_sphere hd hg z hz]
    congr 2
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [h1, lintegral_radius_mul_linear (fun r => 1 - r) (by fun_prop),
    lintegral_sphereLaw_linear_sq hd]
  have hi : Integrable (fun g : Fin d → ℝ => (1 - radius g) ^ 2) (normalLaw d) := by
    have h : ∀ g : Fin d → ℝ, (1 - radius g) ^ 2 = 1 - 2 * radius g + radius g ^ 2 := by
      intro g; ring
    simp_rw [h]
    exact ((integrable_const 1).sub ((integrable_radius d).const_mul 2)).add
      (integrable_radius_sq d)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun g => sq_nonneg _),
    ← ENNReal.ofReal_mul (integral_nonneg fun g => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (integral_one_sub_radius_sq_le hd)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end SharpLossBarrierAveragingAnyFixedNumberJointly
