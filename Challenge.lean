/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The sharp loss barrier for averaging jointly matched linear networks

The definitions come first: the random frames, the relabelings of hidden units, the linear networks
with dropout masks, the minimax excess loss of averaged networks, the limiting cost `C_(k,L)`, and
the matrices of a joint matching. Then come the statements, whose proofs in this file are
placeholders. Models, layers, blocks and coordinates are numbered from `0`.
-/

@[expose] public section

noncomputable section

namespace SharpLossBarrierAveragingAnyFixedNumberJointly

open MeasureTheory Filter Topology

/-! ## Random frames -/

/-- The group `O(d)` of real orthogonal `d × d` matrices is compact. The next definition uses this
to normalize Haar measure. -/
theorem isCompact_univ_orthogonalGroup (d : ℕ) :
    IsCompact (Set.univ : Set (Matrix.orthogonalGroup (Fin d) ℝ)) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d =>
      Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed :
      IsClosed {A : Matrix (Fin d) (Fin d) ℝ | A ∈ Matrix.orthogonalGroup (Fin d) ℝ} := by
    simp only [Matrix.mem_orthogonalGroup_iff]
    have hid : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => A := continuous_id
    exact isClosed_eq (hid.matrix_mul hid.matrix_transpose) continuous_const
  have hsub : {A : Matrix (Fin d) (Fin d) ℝ | A ∈ Matrix.orthogonalGroup (Fin d) ℝ} ⊆
      Set.univ.pi fun _ : Fin d => Set.univ.pi fun _ : Fin d => Set.Icc (-1 : ℝ) 1 := by
    intro A hA i _ j _
    have h := entry_norm_bound_of_unitary hA i j
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h
  have hcompact :
      IsCompact {A : Matrix (Fin d) (Fin d) ℝ | A ∈ Matrix.orthogonalGroup (Fin d) ℝ} :=
    IsCompact.of_isClosed_subset hbox hclosed hsub
  exact isCompact_iff_isCompact_univ.mp hcompact

/-- The Haar probability measure on the orthogonal group `O(d)`: Mathlib's Haar measure, scaled so
that the whole group has measure `1`. It is the law of a Haar-uniform orthogonal matrix. -/
def haarOrthogonal (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  Measure.haarMeasure
    { carrier := Set.univ
      isCompact' := isCompact_univ_orthogonalGroup d
      interior_nonempty' := ⟨1, mem_interior_iff_mem_nhds.mpr Filter.univ_mem⟩ }

/-- The joint law of all the orthogonal blocks. The block with index `(i, j, b)` is block number
`b` of the frame of model `i` in hidden layer `j`. There are `k` models, `L` hidden layers and `c`
blocks in each frame. All `k L c` blocks are independent and Haar-uniform on `O(d)`. -/
def haarStackLaw (k L c d : ℕ) :
    Measure (Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) :=
  Measure.pi fun _ => haarOrthogonal d

/-- The number of blocks `c = ⌈exp(ρ d)⌉`. -/
def blockCount (ρ : ℝ) (d : ℕ) : ℕ :=
  ⌈Real.exp (ρ * d)⌉₊

/-- The frame `F_j^i` of model `i` in hidden layer `j`: the vertical stack of its `c` orthogonal
blocks. It has `n = c d` rows, one for each hidden unit. The row with index `(b, r)` is row `r` of
block `b`. -/
def frame {k L c d : ℕ} (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin k) (j : Fin L) : Matrix (Fin c × Fin d) (Fin d) ℝ :=
  Matrix.of fun x s => (F (i, j, x.1) : Matrix (Fin d) (Fin d) ℝ) x.2 s

/-! ## Relabeling the hidden units -/

/-- The two classes of labelings: ordinary permutations, and permutations with signs. -/
inductive LabelClass : Type
  | ordinary
  | signed

/-- The matrices allowed as a relabeling of one hidden layer. In the class `ordinary` they are the
permutation matrices. In the class `signed` they are the matrices with exactly one nonzero entry in
each row and in each column, where every nonzero entry is `1` or `-1`. -/
def labelMatrices {n : Type} [Fintype n] [DecidableEq n] : LabelClass → Set (Matrix n n ℝ)
  | LabelClass.ordinary => {P | ∃ σ : Equiv.Perm n, P = σ.permMatrix ℝ}
  | LabelClass.signed => {P | (∀ x, ∃! y, P x y ≠ 0) ∧ (∀ y, ∃! x, P x y ≠ 0) ∧
      ∀ x y, P x y = 0 ∨ P x y = 1 ∨ P x y = -1}

/-- `P` is a labeling of the given class: it has one matrix `P_j^i` of that class for each model `i`
and each hidden layer `j`, and the matrices of the first model are the identity. -/
def IsLabeling {k L : ℕ} {n : Type} [Fintype n] [DecidableEq n] (cls : LabelClass)
    (P : Fin k → Fin L → Matrix n n ℝ) : Prop :=
  (∀ i j, P i j ∈ labelMatrices cls) ∧ ∀ (i : Fin k) (j : Fin L), (i : ℕ) = 0 → P i j = 1

/-- The relabeled frames `H_j^i = P_j^i F_j^i` of model `i`, for all hidden layers `j`. -/
def relabeledFrames {k L c d : ℕ}
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) (i : Fin k) (j : Fin L) :
    Matrix (Fin c × Fin d) (Fin d) ℝ :=
  P i j * frame F i j

/-! ## Linear networks and their dropout loss -/

/-- The weight matrices of a real linear network without biases. It has `L` hidden layers, all with
the units `n`, and `d` input and `d` output coordinates. The first weight matrix `W_1` is `first`.
Entry `j` of `mid`, counted from `0`, is `W_(j+2)`, which goes from hidden layer `j + 1` to hidden
layer `j + 2`. The final weight matrix `W_(L+1)` is `last`. -/
structure Weights (L d : ℕ) (n : Type) : Type where
  /-- The weight matrix from the input to the first hidden layer. -/
  first : Matrix n (Fin d) ℝ
  /-- The weight matrices between consecutive hidden layers. -/
  mid : Fin (L - 1) → Matrix n n ℝ
  /-- The weight matrix from the last hidden layer to the output. -/
  last : Matrix (Fin d) n ℝ

/-- The output scale `g = (c / (c + a))^L`. -/
def outputScale (a : ℝ) (c L : ℕ) : ℝ :=
  ((c : ℝ) / (c + a)) ^ L

/-- The network `W(H)` of a tuple of frames `H_1, …, H_L`, which are indexed from `0` here:
`W_1 = H_1`, `W_j = H_j H_(j-1)ᵀ / c` for `2 ≤ j ≤ L`, and `W_(L+1) = g H_Lᵀ / c`. -/
def frameWeights {L d : ℕ} {n : Type} [Fintype n] (hL : 2 ≤ L) (c : ℕ) (g : ℝ)
    (H : Fin L → Matrix n (Fin d) ℝ) : Weights L d n where
  first := H ⟨0, Nat.lt_of_lt_of_le Nat.two_pos hL⟩
  mid := fun j => (c : ℝ)⁻¹ • (H ⟨j + 1, Nat.add_lt_of_lt_sub j.2⟩ *
    (H ⟨j, Nat.lt_of_lt_of_le j.2 (Nat.sub_le L 1)⟩).transpose)
  last := (g / c) •
    (H ⟨L - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.two_pos hL) Nat.one_pos⟩).transpose

/-- The average `∑ i, p_i W^i` of `k` networks, taken separately at each weight matrix with the same
coefficients `p`. -/
def averageWeights {k L d : ℕ} {n : Type} (p : Fin k → ℝ) (W : Fin k → Weights L d n) :
    Weights L d n where
  first := ∑ i, p i • (W i).first
  mid := fun j => ∑ i, p i • (W i).mid j
  last := ∑ i, p i • (W i).last

/-- The product `D_(j+1) W_(j+1) ⋯ D_1 W_1`, which maps the input to the masked values in hidden
layer `j + 1`. Here `D` holds the diagonals of the masks, and layers are counted from `0`, so
`D 0` is the diagonal of `D_1`. -/
def hiddenMap {L d : ℕ} {n : Type} [Fintype n] [DecidableEq n] (W : Weights L d n)
    (D : Fin L → n → ℝ) : (j : ℕ) → j < L → Matrix n (Fin d) ℝ
  | 0, h => Matrix.diagonal (D ⟨0, h⟩) * W.first
  | j + 1, h => Matrix.diagonal (D ⟨j + 1, h⟩) *
      (W.mid ⟨j, Nat.lt_sub_of_add_lt h⟩ * hiddenMap W D j (Nat.lt_of_succ_lt h))

/-- The masked network map `W_(L+1) D_L W_L ⋯ D_1 W_1`, a `d × d` matrix. With all mask entries
equal to `1` it is the product of the weight matrices. -/
def maskedMap {L d : ℕ} {n : Type} [Fintype n] [DecidableEq n] (hL : 2 ≤ L) (W : Weights L d n)
    (D : Fin L → n → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  W.last * hiddenMap W D (L - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.two_pos hL) Nat.one_pos)

/-- The squared Frobenius norm of a matrix, which is the sum of the squares of its entries. -/
def frobSq {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  ∑ i, ∑ j, X i j ^ 2

/-- The law of one mask entry, for `a > 0`: the value is `1 + a` with probability `1 / (1 + a)`, and
`0` with the remaining probability `a / (1 + a)`. -/
def maskLaw (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / (1 + a)) • Measure.dirac (1 + a) +
    ENNReal.ofReal (a / (1 + a)) • Measure.dirac 0

/-- The dropout loss `R(W) = E_D ‖W_(L+1) D_L W_L ⋯ D_1 W_1 - I‖_F²`. The entries of all the
diagonal masks are independent with law `maskLaw a`. -/
def risk {L d : ℕ} {n : Type} [Fintype n] [DecidableEq n] (hL : 2 ≤ L) (a : ℝ)
    (W : Weights L d n) : ℝ :=
  ∫ D : Fin L → n → ℝ, frobSq (maskedMap hL W D - 1)
    ∂(Measure.pi fun _ : Fin L => Measure.pi fun _ : n => maskLaw a)

/-! ## The barrier for one shared labeling -/

/-- The normalized excess loss `E(P, p) = (R(∑ i, p_i W(H^i)) - d (1 - g)) / d`, where `H^i` are the
frames of model `i` relabeled by `P`. The averaged network uses the same `p` at every weight
matrix. -/
def excess {k L c d : ℕ} (hL : 2 ≤ L) (a : ℝ)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ)
    (P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ) (p : Fin k → ℝ) : ℝ :=
  (risk hL a (averageWeights p fun i =>
      frameWeights hL c (outputScale a c L) (relabeledFrames F P i)) -
    d * (1 - outputScale a c L)) / d

/-- The set `Π_k` of all probability vectors on `k` models: the entries are nonnegative and sum
to `1`. -/
def probVectors (k : ℕ) : Set (Fin k → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The number `min_P max_(p ∈ T) E(P, p)`, over the labelings `P` of the given class, for a set
`T` of averaging coefficients. One labeling `P` is used for all `p` in `T`. The minimum and the
maximum are written as an infimum and a supremum, and `minimax_attained` shows that they are
attained when `T` is compact and nonempty. For `T = probVectors k` this is `Δ_(d,k)`. -/
def minimaxExcess {k L c d : ℕ} (hL : 2 ≤ L) (cls : LabelClass) (a : ℝ)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (T : Set (Fin k → ℝ)) : ℝ :=
  sInf {v | ∃ P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ,
    IsLabeling cls P ∧ v = sSup ((fun p => excess hL a F P p) '' T)}

/-- The probability vectors on `k` models with at most two nonzero entries. With this set of
coefficients, `minimaxExcess` is `Γ_(d,k)`. -/
def pairPoints (k : ℕ) : Set (Fin k → ℝ) :=
  {p | p ∈ probVectors k ∧ ∃ i l : Fin k, ∀ m, m ≠ i → m ≠ l → p m = 0}

/-- The midpoints of the pairs of distinct models among the first three: both models of the pair
have coefficient `1/2`, and all others have coefficient `0`. For `k ≥ 3` there are three of them.
-/
def firstMidpoints (k : ℕ) : Set (Fin k → ℝ) :=
  {p | ∃ i l : Fin k, i < l ∧ (l : ℕ) < 3 ∧ p = Pi.single i (1 / 2) + Pi.single l (1 / 2)}

/-! ## The limiting cost -/

/-- The rate `J_k(u) = -(log(k u) + (k-1) log(k (1-u) / (k-1))) / (2 (k-1))`, with natural
logarithms. It is used for `k ≥ 2` and `1/k ≤ u < 1`. -/
def rate (k : ℕ) (u : ℝ) : ℝ :=
  -(Real.log (k * u) + (k - 1) * Real.log (k * (1 - u) / (k - 1))) / (2 * (k - 1))

/-- The inverse `J_k⁻¹ : [0, ∞) → [1/k, 1)` of the rate. For `k ≥ 2` and `r ≥ 0` it is the only
point `u` of `[1/k, 1)` with `J_k(u) = r`, by `rate_bijective`. -/
def rateInv (k : ℕ) (r : ℝ) : ℝ :=
  Function.invFunOn (rate k) (Set.Ico (1 / (k : ℝ)) 1) r

/-- The cost `h_(k,L)(r) = (1 - (J_k⁻¹(r))^L)²` of an input direction with rate `r ≥ 0`. -/
def cost (k L : ℕ) (r : ℝ) : ℝ :=
  (1 - rateInv k r ^ L) ^ 2

/-- The least average cost `C_(k,L)(x)`: the infimum of `∑ i, θ_i h_(k,L)(r_i)` over all finite
lists of rates `r_i ≥ 0` with probability weights `θ_i ≥ 0` whose mean rate `∑ i, θ_i r_i` is at
most `x`. It is used for `x ≥ 0`. -/
def envelope (k L : ℕ) (x : ℝ) : ℝ :=
  sInf {v | ∃ (m : ℕ) (θ r : Fin m → ℝ), 1 ≤ m ∧ (∀ i, 0 ≤ θ i) ∧ (∀ i, 0 ≤ r i) ∧
    ∑ i, θ i = 1 ∧ ∑ i, θ i * r i ≤ x ∧ v = ∑ i, θ i * cost k L (r i)}

/-- The threshold depth `L_*(k)`, for `k ≥ 2`: it is `7, 5, 4` for `k = 2, 3, 4`, it is `3` for
`5 ≤ k ≤ 11`, and it is `2` for `k ≥ 12`. -/
def thresholdDepth (k : ℕ) : ℕ :=
  if k = 2 then 7 else if k = 3 then 5 else if k = 4 then 4 else if k ≤ 11 then 3 else 2

/-! ## The matrices of a joint matching -/

/-- The set `M_j` of all matrices `S = [(H_j^i)ᵀ H_j^l / c]`, with `i` and `l` ranging over the
models, that come from hidden layer `j` when the labeling ranges over the given class. They are
`k d × k d` matrices. The index `(i, s)` is coordinate `s` of model `i`. -/
def matchedGrams {k L c d : ℕ} (cls : LabelClass)
    (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin L) :
    Set (Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) :=
  {S | ∃ P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ, IsLabeling cls P ∧
    S = Matrix.of fun x y =>
      ((relabeledFrames F P x.1 j).transpose * relabeledFrames F P y.1 j) x.2 y.2 / c}

/-- The set `𝒮_(d,k)(ρ)`: the positive definite symmetric `k d × k d` matrices whose diagonal
blocks are the identity and which satisfy `-log det S_A / (2 d) ≤ (|A| - 1) ρ` for every set `A`
of at least two models. Here `S_A` is the principal submatrix on the blocks in `A`. -/
def gramRegion (k d : ℕ) (ρ : ℝ) : Set (Matrix (Fin k × Fin d) (Fin k × Fin d) ℝ) :=
  {S | S.PosDef ∧
    (∀ (i : Fin k) (s t : Fin d), S (i, s) (i, t) = (1 : Matrix (Fin d) (Fin d) ℝ) s t) ∧
    ∀ A : Finset (Fin k), 2 ≤ A.card →
      -Real.log (S.submatrix (fun x : {i // i ∈ A} × Fin d => ((x.1 : Fin k), x.2))
        (fun x : {i // i ∈ A} × Fin d => ((x.1 : Fin k), x.2))).det / (2 * d) ≤
        ((A.card : ℝ) - 1) * ρ}

open scoped Matrix.Norms.L2Operator in
/-- The Hausdorff distance between two sets of square matrices for the Euclidean operator norm: the
larger of `sup_(X ∈ U) inf_(Y ∈ V) ‖X - Y‖` and `sup_(Y ∈ V) inf_(X ∈ U) ‖X - Y‖`. Its values are in
`[0, ∞]`. -/
def gramDist {n : Type} [Fintype n] [DecidableEq n] (U V : Set (Matrix n n ℝ)) : ENNReal :=
  Metric.hausdorffEDist U V

/-! ## The limiting barrier -/

/-- **Main theorem.** Fix the numbers `k ≥ 2` of models and `L ≥ 2` of hidden layers, and real
numbers `a, ρ > 0`. Let `c = ⌈exp(ρ d)⌉`, and let all blocks of the frames be independent and
Haar-uniform on `O(d)`.

1. For ordinary and for signed relabelings, the barrier `Δ_(d,k) = min_P max_p E(P, p)` over all
   probability vectors `p` tends to `C_(k,L)(ρ)` in probability as `d → ∞`: for every `ε > 0` the
   probability that they differ by more than `ε` tends to `0`. One labeling `P` is used for all
   `p`.
2. The limit is strictly increasing in the number of models: `C_(m,L)(ρ) < C_(m',L)(ρ)` for
   `2 ≤ m < m'`. -/
theorem simplex_matching_limit (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (a ρ : ℝ) (ha : 0 < a)
    (hρ : 0 < ρ) :
    (∀ (cls : LabelClass) (ε : ℝ), 0 < ε →
      Tendsto (fun d : ℕ => haarStackLaw k L (blockCount ρ d) d
        {F | ε < |minimaxExcess hL cls a F (probVectors k) - envelope k L ρ|}) atTop (𝓝 0)) ∧
    StrictMonoOn (fun m : ℕ => envelope m L ρ) (Set.Ici 2) := by
  sorry

/-- **Quantitative form, all on one event.** Fix `k, L ≥ 2` and `a, ρ > 0`. There are `K`, `ε > 0`
and `d₀`, which depend only on these four numbers, such that for every `d ≥ d₀` one event `G` of
probability at least `1 - exp(-d³)` has the following properties for every choice of frames in `G`
and for both classes of labelings.

1. The barrier `Δ_(d,k)` over all probability vectors differs from `C_(k,L)(ρ)` by at most
   `K √(log d / d)`.
2. The same bound holds when only the uniform average `p = (1/k, …, 1/k)` is tested.
3. In every hidden layer, the Hausdorff distance in operator norm between the set `M_j` of
   matrices of labelings and the region `𝒮_(d,k)(ρ)` is at most `K √(log d / d)`.
4. If `k ≥ 3`, the barrier `Γ_(d,k)` over the probability vectors with at most two nonzero entries
   is at least `C_(2,L)(ρ) + ε`. The same lower bound holds when only the three midpoints of pairs
   among the first three models are tested. -/
theorem joint_matching_event (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) (a ρ : ℝ) (ha : 0 < a)
    (hρ : 0 < ρ) :
    ∃ (K ε : ℝ) (d₀ : ℕ), 0 < ε ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ G : Set (Fin k × Fin L × Fin (blockCount ρ d) → Matrix.orthogonalGroup (Fin d) ℝ),
        MeasurableSet G ∧
        ENNReal.ofReal (1 - Real.exp (-(d : ℝ) ^ 3)) ≤ haarStackLaw k L (blockCount ρ d) d G ∧
        ∀ F ∈ G, ∀ cls : LabelClass,
          |minimaxExcess hL cls a F (probVectors k) - envelope k L ρ| ≤
            K * Real.sqrt (Real.log d / d) ∧
          |minimaxExcess hL cls a F {fun _ => 1 / (k : ℝ)} - envelope k L ρ| ≤
            K * Real.sqrt (Real.log d / d) ∧
          (∀ j : Fin L, gramDist (matchedGrams cls F j) (gramRegion k d ρ) ≤
            ENNReal.ofReal (K * Real.sqrt (Real.log d / d))) ∧
          (3 ≤ k →
            envelope 2 L ρ + ε ≤ minimaxExcess hL cls a F (pairPoints k) ∧
            envelope 2 L ρ + ε ≤ minimaxExcess hL cls a F (firstMidpoints k)) := by
  sorry

/-- **Two models.** For `L ≥ 2` and `a, ρ > 0` the barrier for two models tends to `C_(2,L)(ρ)` in
probability as `d → ∞`, for ordinary and for signed relabelings. The inverse rate in this limit is
`J_2⁻¹(r) = (1 + √(1 - e^(-2r))) / 2` for `r ≥ 0`. -/
theorem two_model_limit (L : ℕ) (hL : 2 ≤ L) (a ρ : ℝ) (ha : 0 < a) (hρ : 0 < ρ) :
    (∀ (cls : LabelClass) (ε : ℝ), 0 < ε →
      Tendsto (fun d : ℕ => haarStackLaw 2 L (blockCount ρ d) d
        {F | ε < |minimaxExcess hL cls a F (probVectors 2) - envelope 2 L ρ|}) atTop (𝓝 0)) ∧
    ∀ r : ℝ, 0 ≤ r → rateInv 2 r = (1 + Real.sqrt (1 - Real.exp (-2 * r))) / 2 := by
  sorry

/-! ## The limiting cost -/

/-- For `k ≥ 2` the rate `J_k` is strictly increasing on `[1/k, 1)` and maps this interval
bijectively onto `[0, ∞)`. -/
theorem rate_bijective (k : ℕ) (hk : 2 ≤ k) :
    StrictMonoOn (rate k) (Set.Ico (1 / (k : ℝ)) 1) ∧
    Set.BijOn (rate k) (Set.Ico (1 / (k : ℝ)) 1) (Set.Ici 0) := by
  sorry

/-- **When unequal allocations help.** Let `k, L ≥ 2`.

1. If `L < L_*(k)`, then `C_(k,L) = h_(k,L)` on `[0, ∞)`.
2. If `L ≥ L_*(k)`, there is exactly one pair of numbers `0 < s < t` at which the graph of
   `h_(k,L)` has a common tangent, which means that the derivatives of `h_(k,L)` at `s` and at `t`
   are both equal to the slope of the chord between `s` and `t`. On the open interval `(s, t)` the
   function `C_(k,L)` is this chord, and it is strictly below `h_(k,L)`. At all other points of
   `[0, ∞)` it equals `h_(k,L)`. -/
theorem envelope_shape (k L : ℕ) (hk : 2 ≤ k) (hL : 2 ≤ L) :
    (L < thresholdDepth k → ∀ x : ℝ, 0 ≤ x → envelope k L x = cost k L x) ∧
    (thresholdDepth k ≤ L → ∃ s t : ℝ, 0 < s ∧ s < t ∧
      HasDerivAt (cost k L) ((cost k L t - cost k L s) / (t - s)) s ∧
      HasDerivAt (cost k L) ((cost k L t - cost k L s) / (t - s)) t ∧
      (∀ s' t' : ℝ, 0 < s' → s' < t' →
        HasDerivAt (cost k L) ((cost k L t' - cost k L s') / (t' - s')) s' →
        HasDerivAt (cost k L) ((cost k L t' - cost k L s') / (t' - s')) t' → s' = s ∧ t' = t) ∧
      (∀ x ∈ Set.Ioo s t,
        envelope k L x = cost k L s + (cost k L t - cost k L s) / (t - s) * (x - s) ∧
        envelope k L x < cost k L x) ∧
      ∀ x : ℝ, 0 ≤ x → x ∉ Set.Ioo s t → envelope k L x = cost k L x) := by
  sorry

/-! ## The networks and the minimax problem -/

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
  sorry

/-- **The minimum and the maximum are attained.** Let `L ≥ 2` and `a > 0`, and let `T` be a nonempty
compact set of coefficient vectors. For every choice of frames and either class there are a labeling
`P` and a point `p ∈ T` with `E(P, p) = min_P max_(q ∈ T) E(P, q)`, where `p` maximizes `E(P, ·)` on
`T`, and no labeling has a smaller maximum over `T`. The four sets of coefficients used above are
compact, and they are nonempty for `k ≥ 3`. -/
theorem minimax_attained {k L c d : ℕ} (hL : 2 ≤ L) (a : ℝ) (ha : 0 < a) :
    (∀ (F : Fin k × Fin L × Fin c → Matrix.orthogonalGroup (Fin d) ℝ) (cls : LabelClass)
      (T : Set (Fin k → ℝ)), IsCompact T → T.Nonempty →
      ∃ P : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ, IsLabeling cls P ∧
        (∃ p ∈ T, excess hL a F P p = minimaxExcess hL cls a F T ∧
          ∀ q ∈ T, excess hL a F P q ≤ excess hL a F P p) ∧
        ∀ P' : Fin k → Fin L → Matrix (Fin c × Fin d) (Fin c × Fin d) ℝ, IsLabeling cls P' →
          ∃ q ∈ T, minimaxExcess hL cls a F T ≤ excess hL a F P' q) ∧
    ∀ T ∈ ({probVectors k, {fun _ => 1 / (k : ℝ)}, pairPoints k, firstMidpoints k} :
        Set (Set (Fin k → ℝ))), IsCompact T ∧ (3 ≤ k → T.Nonempty) := by
  sorry

end SharpLossBarrierAveragingAnyFixedNumberJointly
