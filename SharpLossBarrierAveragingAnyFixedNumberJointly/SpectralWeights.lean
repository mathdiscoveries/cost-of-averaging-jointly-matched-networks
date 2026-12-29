/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the leading eigenvalues, as an inequality for weights

The written proof bounds the cost of the leading eigenvalues of `S / k` by tracing a subspace in
each model and comparing prefix sums. Here the same information is kept in a table of nonnegative
weights. Row `i` belongs to the `i`-th vector of an adapted basis of every model, the columns `j` in
`Fin d` belong to the leading eigenvalues `l j`, and the columns in `R` belong to the other
eigenvalues `m`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

section Weights

variable {d : ℕ} {R : Type} [Fintype R] {k : ℝ} {D : Fin d → Fin d → ℝ} {C : Fin d → R → ℝ}
  {l : Fin d → ℝ} {m : R → ℝ}

/-- This replaces the Rayleigh quotient on the first block in Section 5. -/
theorem leading_ge (hk : 0 < k) (hD : ∀ i j, 0 ≤ D i j) (hC : ∀ i r, 0 ≤ C i r)
    (htri : ∀ i j, j < i → D i j = 0) (hrow : ∀ i, ∑ j, D i j + ∑ r, C i r = k)
    (hval : ∀ i, ∑ j, D i j * l j + ∑ r, C i r * m r = 1) (hl : Antitone l)
    (hlm : ∀ i r, m r ≤ l i) (i : Fin d) : 1 / k ≤ l i := by
  have h1 : ∑ j, D i j * l j ≤ ∑ j, D i j * l i := Finset.sum_le_sum fun j _ => by
    rcases lt_or_ge j i with h | h
    · rw [htri i j h, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hl h) (hD i j)
  have h2 : ∑ r, C i r * m r ≤ ∑ r, C i r * l i :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hlm i r) (hC i r)
  rw [← Finset.sum_mul] at h1 h2
  have h3 : 1 ≤ k * l i := by
    rw [← hval i, ← hrow i, add_mul]
    exact add_le_add h1 h2
  rw [div_le_iff₀ hk]
  linarith

/-- The step that places the leading eigenvalues in the domain of the rate. The written proof reads
it off from the trace. -/
theorem leading_lt_one (hk : 1 < k) (hC : ∀ i r, 0 ≤ C i r)
    (htri : ∀ i j, j < i → D i j = 0) (hcol : ∀ j, ∑ i, D i j = 1)
    (hD : ∀ i j, 0 ≤ D i j) (hrow : ∀ i, ∑ j, D i j + ∑ r, C i r = k)
    (hval : ∀ i, ∑ j, D i j * l j + ∑ r, C i r * m r = 1) (hl : Antitone l)
    (hl0 : ∀ i, 0 < l i) (hm0 : ∀ r, 0 < m r) (i : Fin d) : l i < 1 := by
  have hd : 0 < d := i.pos
  set z : Fin d := ⟨0, hd⟩ with hz
  have hzle : ∀ j : Fin d, z ≤ j := fun j => Nat.zero_le _
  have hzz : D z z = 1 := by
    rw [← hcol z, Finset.sum_eq_single z]
    · intro j _ hj
      exact htri j z (lt_of_le_of_ne (hzle j) (Ne.symm hj))
    · intro h; exact absurd (Finset.mem_univ z) h
  refine lt_of_le_of_lt (hl (hzle i)) ?_
  have hrow' : ∑ j ∈ Finset.univ.erase z, D z j + ∑ r, C z r = k - 1 := by
    have h := hrow z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hzz] at h
    linarith
  have hval' : ∑ j ∈ Finset.univ.erase z, D z j * l j + ∑ r, C z r * m r = 1 - l z := by
    have h := hval z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z), hzz] at h
    linarith
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.erase z, D z j * l j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hD z j) (hl0 j).le
  have h2 : 0 ≤ ∑ r, C z r * m r := Finset.sum_nonneg fun r _ => mul_nonneg (hC z r) (hm0 r).le
  by_contra hcon
  have h3 : ∑ j ∈ Finset.univ.erase z, D z j * l j = 0 := by linarith
  have h4 : ∑ r, C z r * m r = 0 := by linarith
  have h5 : ∑ j ∈ Finset.univ.erase z, D z j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hD z j) (hl0 j).le).mp h3 j hj
    exact (mul_eq_zero.mp this).resolve_right (hl0 j).ne'
  have h6 : ∑ r, C z r = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => mul_nonneg (hC z r) (hm0 r).le).mp h4 r hr
    exact (mul_eq_zero.mp this).resolve_right (hm0 r).ne'
  linarith

/-- The comparison `∑ log v_ν ≤ ∑ log z_ν` before (14) in Section 5. The tangent of the logarithm at
`z_i` is used in every row, and the rows are compared through the unit column sums. -/
theorem sum_log_rest_le (hk : 1 < k) (hD : ∀ i j, 0 ≤ D i j) (hC : ∀ i r, 0 ≤ C i r)
    (htri : ∀ i j, j < i → D i j = 0) (hcol : ∀ j, ∑ i, D i j = 1)
    (hcolC : ∀ r, ∑ i, C i r = 1) (hrow : ∀ i, ∑ j, D i j + ∑ r, C i r = k)
    (hval : ∀ i, ∑ j, D i j * l j + ∑ r, C i r * m r = 1) (hl : Antitone l)
    (hlm : ∀ i r, m r ≤ l i) (hl0 : ∀ i, 0 < l i) (hm0 : ∀ r, 0 < m r) :
    ∑ r, Real.log (m r) ≤ (k - 1) * ∑ i, Real.log ((1 - l i) / (k - 1)) := by
  have hk1 : 0 < k - 1 := by linarith
  have hge := leading_ge (by linarith) hD hC htri hrow hval hl hlm
  have hlt := leading_lt_one hk hC htri hcol hD hrow hval hl hl0 hm0
  set z : Fin d → ℝ := fun i => (1 - l i) / (k - 1) with hz
  have hz0 : ∀ i, 0 < z i := fun i => div_pos (by linarith [hlt i]) hk1
  have hzl : ∀ i, (k - 1) * z i = 1 - l i := fun i => by rw [hz]; field_simp
  have hzle : ∀ j, z j ≤ l j := by
    intro j
    have h1 : 1 ≤ l j * k := (div_le_iff₀ (by linarith)).mp (hge j)
    rw [hz]
    simp only
    rw [div_le_iff₀ hk1]
    linarith
  have hzmono : Monotone z := fun i j hij =>
    div_le_div_of_nonneg_right (by linarith [hl hij]) hk1.le
  -- the tangent bound in every row
  have h1 : ∑ r, Real.log (m r) ≤ ∑ i, ∑ r, C i r * (Real.log (z i) + m r / z i - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun r _ => ?_
    calc Real.log (m r) = ∑ i, C i r * Real.log (m r) := by
          rw [← Finset.sum_mul, hcolC r, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hC i r)
    have h := Real.log_le_sub_one_of_pos (div_pos (hm0 r) (hz0 i))
    rw [Real.log_div (hm0 r).ne' (hz0 i).ne'] at h
    linarith
  have h2 : ∀ i, ∑ r, C i r * (Real.log (z i) + m r / z i - 1) =
      (k - 1) * Real.log (z i) + (Real.log (z i) + l i / z i - 1) -
        ∑ j, D i j * (Real.log (z i) + l j / z i - 1) := by
    intro i
    have e1 : ∑ r, C i r * (Real.log (z i) + m r / z i - 1) =
        (∑ r, C i r) * (Real.log (z i) - 1) + (∑ r, C i r * m r) / z i := by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have e2 : ∑ j, D i j * (Real.log (z i) + l j / z i - 1) =
        (∑ j, D i j) * (Real.log (z i) - 1) + (∑ j, D i j * l j) / z i := by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have e3 : ∑ r, C i r = k - ∑ j, D i j := by linarith [hrow i]
    have e4 : ∑ r, C i r * m r = 1 - ∑ j, D i j * l j := by linarith [hval i]
    have e5 : 1 / z i = (k - 1) + l i / z i := by
      have := hzl i
      have h0 := (hz0 i).ne'
      field_simp
      linarith
    rw [e1, e2, e3, e4, sub_div, e5]
    ring
  have h3 : ∑ i, (Real.log (z i) + l i / z i - 1) ≤
      ∑ i, ∑ j, D i j * (Real.log (z i) + l j / z i - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc Real.log (z j) + l j / z j - 1 = ∑ i, D i j * (Real.log (z j) + l j / z j - 1) := by
          rw [← Finset.sum_mul, hcol j, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => ?_
    rcases lt_or_ge j i with h | h
    · rw [htri i j h, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hD i j)
    have a1 := Real.log_le_sub_one_of_pos (div_pos (hz0 j) (hz0 i))
    rw [Real.log_div (hz0 j).ne' (hz0 i).ne'] at a1
    have a2 : z j / z i - 1 ≤ l j / z i - l j / z j := by
      have a3 : l j / z i - l j / z j - (z j / z i - 1) =
          (l j - z j) * (z j - z i) / (z i * z j) := by
        have := (hz0 i).ne'
        have := (hz0 j).ne'
        field_simp
      have a4 : 0 ≤ (l j - z j) * (z j - z i) / (z i * z j) :=
        div_nonneg (mul_nonneg (by linarith [hzle j]) (by linarith [hzmono h]))
          (mul_nonneg (hz0 i).le (hz0 j).le)
      linarith
    linarith
  calc _ ≤ _ := h1
    _ = _ := Finset.sum_congr rfl fun i _ => h2 i
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith

end Weights

/-- The rearrangement behind the step from arbitrary orthonormal vectors to the leading
eigenvectors. -/
theorem sum_weights_le_leading {d : ℕ} {R : Type} [Fintype R] {f : Fin d → ℝ} {g : R → ℝ}
    (hgf : ∀ i r, g r ≤ f i) {w : Fin d → ℝ} {v : R → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hv : ∀ r, 0 ≤ v r) (htot : ∑ i, w i + ∑ r, v r = d) :
    ∑ i, w i * f i + ∑ r, v r * g r ≤ ∑ i, f i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : ∑ r, v r = 0 := by simpa using htot
    have h0 : ∀ r, v r = 0 := fun r =>
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hv r).mp h r (Finset.mem_univ r)
    simp [h0]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    have h1 : ∑ r, v r * g r ≤ (∑ r, v r) * f i₀ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hgf i₀ r) (hv r)
    have h2 : ∑ r, v r = ∑ i, (1 - w i) := by
      rw [Finset.sum_sub_distrib]; simp; linarith
    rw [h2, Finset.sum_mul] at h1
    calc _ ≤ ∑ i, w i * f i + ∑ i, (1 - w i) * f i₀ := by linarith
      _ = ∑ i, (w i * f i + (1 - w i) * f i₀) := by rw [Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (hi₀ i) (sub_nonneg.mpr (hw1 i))
        linarith

end SharpLossBarrierAveragingAnyFixedNumberJointly
