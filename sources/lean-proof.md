# How the Lean proof works

The Lean proof has the plan of `proof.md`: an outer bound from Gaussian scores, a rounding theorem for
sparse fractional matchings, tilted random lists for the reverse inclusion, a reduction of the loss to
Gram matrices, a spectral lower bound, a diagonal construction, a one-variable study of the cost, and a
gap for three midpoints. Several steps are proved in another way. Section 2 goes through the written
proof from start to end and names the Lean theorem for each step.

All names are in the namespace `SharpLossBarrierAveragingAnyFixedNumberJointly`, and all files are in
the folder of that name. Models, layers and coordinates are numbered from 0. The number b = √(log d / d)
is `slack d`, the matrix S of a labeling in layer j is `layerGram F P j`, the loss f_p is `meanLoss`
at the weights √p_i, and ℓ_T is `score T`.

## 1. Where the Lean proof takes another route

**The outer bound (Section 1).** The written proof bounds the largest packing of high tuples by its mean
and a martingale inequality. `measure_hasPacking_le` uses a union bound instead. A family of tuples
whose blocks are different in every model has independent members, so the probability that all of them
are high is a product. Summing over all families of M tuples gives the tail directly. A greedy choice
(`card_le_of_not_hasPacking`) passes from different blocks to different rows and costs a factor s d.

**Rounding (Section 2).** One round has no equalizing coins. An edge survives when no active edge
touches it. Its weight is then multiplied by 1-η and divided by the probability of this event, so its
mean falls by the factor 1-η. Trimming acts on all vertices at once and needs no order. The
random matching is recorded only by its vector of edge probabilities, a point in the convex hull of
the matchings (`matchHull`), so no auxiliary randomness has to be measurable. The errors of the rounds
satisfy a_{t+1} = kη² + Cs + (1-η) a_t, where C depends on k and s is a bound for the square root of
the codegrees. The result `exists_rounding` holds for every η with 0 < η ≤ 1/2 and every number R of
rounds with δ(1-η)^{-kR} ≤ 1, and is used with η = d^-3.

**Tilted lists (Section 3).** The weight W is averaged over the independent radii first. This gives a
function W° on the product of spheres with the same bounds (6) and (7), so the lists consist of scaled
rows from the start and no radii are attached to the frames. There are d^12 batches of equal size, and
the blocks that are left over keep their places. For the concentration, Hoeffding's inequality is
applied to the trimmed weights of the batches (`measure_batch_deviation_le`). The matchings are then
chosen without probability: `exists_selection` picks one matching per batch and row position so that
the sum of the squared deviations is at most the bound for its mean.

**The leading eigenvalues (Section 5).** The written proof traces a subspace in each model, gets the
prefix sums (13) and sums by parts. Lean takes in every model an orthonormal basis adapted to the
leading eigenvectors by the Gram-Schmidt process. The squared coefficients form a triangular table of
nonnegative weights with known row and column sums. The tangent of the logarithm in each row then
gives the bound on ∑ log v directly (`sum_log_rest_le`), and (13) itself is not stated.

**The lower bound (Section 6).** Exterior powers do not occur. `exists_singular_bound` applies the
Gram-Schmidt process after each layer. The chain becomes triangular, and every single singular value,
not only the products of the largest ones, is at most a product of diagonal entries between
orthonormal families. The statement of `exists_singular_bound` gives numbers t_i ≥ 0 with these bounds
and with ∑ (1-t_i)² ≤ ‖I - M‖_F², where M is the product of the chain. That the t_i are the singular
values of M is seen only in its proof. `layer_cost` is (14) for such diagonal entries, by Jensen's inequality.

**The diagonal construction (Section 6).** At every p, each diagonal entry of M_p is the weighted sum of
a chain of numbers (`meanMap_diagGram`). Let q in [0, 1) be the correlation in that coordinate. By
Chebyshev's sum inequality in every layer, `pow_le_mean_corrChain` bounds the entry from below by the
explicit number (q + (1-q)/k)^L, which is u^L for q = (ku-1)/(k-1), and from above by 1. This gives the
upper bound for the loss at every p in `exists_diagonal_gram`. The written proof expands the entry into
connected components of a path and compares it with its value at the uniform point. Lean does not state
that this value is u^L, and does not need it.

**The common tangent (Section 7).** The slope is not found through inverse branches of h' and a signed
area. `exists_bitangent` compares the smallest values of h(r) - v r on the two outer pieces, which are
continuous in v and change order. `bitangent_unique` compares two supporting lines.

**The gap (Section 8).** There is no sequence of dimensions and no limit. Every estimate is an
inequality at fixed d, so `pair_gap` gives one ε that works for every d ≥ 1.

## 2. The written proof step by step

"Proved" means that the Lean theorem has the content of the written step, possibly with other
constants. "Replaced" means that Lean proves something else, stated in the last column, which is
enough for the results.

### Introduction

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| the even-parity weights on three lists | proved | `parity_weights` | all vertex sums are 1, and the weights are not a mixture of complete matchings |

### Section 1, the outer bound

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| a scaled row is uniform on the sphere of radius √d | proved | `haar_row_law`, `map_rows` | the law of a row, and the joint law of rows from different blocks |
| S is positive semidefinite with identity diagonal blocks | proved | `layerGram_posSemidef`, `layerGram_unitBlocks` | the same |
| norm at most s on s blocks | proved | `opNorm_le_models` | the same for k models |
| S_{d,k}(ρ) is compact | proved | `isCompact_gramRegion` | the same, for k ≥ 2 and d ≥ 1 |
| (1), and the normal likelihood identity | proved | `tiltLaw_eq_map` | exp ℓ_T is the density of N(0, T) relative to independent standard normals |
| moments of the radius R | proved | `integral_radius_sq`, `integral_radius_ge`, `integral_one_sub_radius_sq_le` | bounds with other constants for the mean and the fluctuation of R/√d |
| (2) | proved | `lintegral_exp_score_le` | the same |
| E Z ≤ e^{-bd/2} | replaced | `measure_high_le`, `eventually_high_count_le` | the probability that a tuple is high, times the number of tuples through one block, is eventually at most a negative power of d |
| concentration of Z by a martingale | replaced | `measure_hasPacking_le`, `card_le_of_not_hasPacking` | a union bound over families of tuples in different blocks |
| the net of tests | proved | `exists_net`, `opNorm_le_of_entries` | representatives of the occupied cells, with closeness in every entry |
| the size of ℓ_T, and its change with T | replaced | `score_le`, `neg_log_det_le_of_test` | an upper bound for ℓ_T on sphere tuples. The change with T is bounded only inside the evaluation at S |
| (3), and the evaluation at T = (1-b)S_A + bI | replaced | `sum_score`, `neg_log_det_le_of_not_hasPacking`, `outer_error_le` | both steps together, as an upper bound for -log det T at this T. The bound (3) for all tests is not stated |
| I((1-t)I + tU) ≤ t I(U) | proved | `log_det_shrink` | the same |
| the shrinkage of S lies in the region | proved | `exists_gramRegion_near`, `outer_bound` | for all large d and each layer, outside an event of probability at most e^{-3d³}, the matrix S of every labeling of either class is within O(b) of the region |

### Section 2, rounding

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| escape probabilities, fresh coins, (5) | replaced | `RoundInput.one_sub_quiet_le`, `RoundInput.second_moment` | the round without coins, with a bound for the mean squared deviation of a new degree from its conditional mean, given whether the vertex survives (no active edge contains it) |
| expected excess O(√δ_*) | proved | `RoundInput.mean_excess`, `RoundInput.mean_trimmed_loss` | the same for the new round |
| trimming in a fixed order | replaced | `RoundInput.trimmed_degree`, `RoundInput.trimmed_loss` | trimming at all vertices at once |
| acceptance with probability at least η(1-kη)w_e | proved | `RoundInput.mean_accept` | the same up to the form of the bound |
| the deficits over T_0 rounds | replaced | `exists_cover` | induction on the number of rounds for points of the convex hull of the matchings |
| completion of the partial matching | proved | `exists_perm_extend` | every matching extends to a tuple of permutations |
| (4) | replaced | `exists_rounding`, `eventually_rounding_error` | (4) with the error C m (η + (1-η)^R + √(δ(1-η)^{-kR})/η), for 0 < η ≤ 1/2 and δ(1-η)^{-kR} ≤ 1. With the parameters used, the second theorem bounds the bracket by 3/d³ for all large d, so the error is at most 3Cm/d³ in place of O(m d^-8) |

### Section 3, realizing the region

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| T is close to Q and slightly inside the region | proved | `shrink_target` | the same |
| the tail of the scores under N(0, T) | proved | `lintegral_exp_mul_score_le`, `tiltLaw_score_tail` | the same with other constants |
| (6) | proved | `tiltLaw_compl_scoreEvent_le`, `lintegral_sphereTilt` | the missing mass is at most d^-M for a chosen M. It is applied with M = 10, and the later steps use the bound d^-8 |
| (7) | proved | `lintegral_marginal_sphereTilt_le` | (7) in integrated form, for the weight on the spheres |
| the bound on the products of the weights of two edges | proved | `lintegral_pair_le`, `sum_agree_le` | the same |
| (8) | replaced | `sum_integral_shared_le`, `integral_trim_loss_le` | the bounds of (8) enter through sums over all pairs of edges |
| ξ ≤ e^{-bd/2} | replaced | `eventually_overlap_le` | the weaker bound (2k²+2) d^6 ξ ≤ e^{-bd/4} for all large d, for the batch size used. The right side is the codegree bound of the Lean proof |
| the removed mass is O(m d^-15) | replaced | `integral_trim_loss_le`, `inner_one` | a bound for the expected loss. In the proof of the second theorem it is at most (k+1) m / d³ with the parameters used, for all large d |
| (9) | replaced | `exists_matching_law` | the bound for the second moment matrix of the matching, given the lists |
| the radial replacement | proved | `lintegral_toSphere_sub_sq_le`, `abs_moment_sub_le` | the second moments of W° are those of T up to O(d^{-1/2}) |
| (10) | replaced | `integral_weightMat`, `abs_integral_trimmed_sub_le`, `opNorm_le_of_block_forms` | the mean of the trimmed weighted second moment matrix is close to T. The matching enters only after the concentration |
| batches, and permutations from the row positions | replaced | `batchPerm`, `abs_batchGram_sub_le` | equal batches with the remaining blocks left in place |
| the first model stays fixed | proved | `permGram_mul`, `inner_bound` | a common permutation of all models does not change S |
| concentration over the batches | replaced | `measure_batch_deviation_le`, `exists_selection` | Hoeffding's inequality for the trimmed weights, then a choice of the matchings |
| the net of targets, all Q at once | proved | `inner_bound` | for all large d and each layer, outside an event of probability at most e^{-3d³}, every Q in the region is within O(b) of the matrix S of an ordinary labeling |
| the single event for all layers | proved | `exists_good_event`, `gramDist_le` | failure probability at most e^{-d³} for all large d |

### Section 4, reduction to Gram matrices

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| K_p(S) is a contraction | proved | `opNorm_scaleGram_le`, `opNorm_meanMap_le` | the same |
| the masked product of the averaged weights | proved | `maskedMap_averageWeights` | the same |
| E(Z_j - K_j)² = (a/c)K_j, and orthogonality of the terms | replaced | `integral_frobSq_step_le`, `integral_frobSq_chain_sub_le` | the variance bound by induction on the layers, one mask at a time |
| the vertex networks | proved | `vertex_networks` | the same |
| (11) | proved | `abs_excess_sub_meanLoss_le` | \|E(P,p) - f_p\| ≤ 6La/c |
| (12) | proved | `meanLoss_sub_le` | the bound by 4 ∑_j ‖S_j - S'_j‖. The version in the Frobenius norm is replaced by `chainPart_error` |
| comparison of the two minimax problems | replaced | `abs_excess_sub_le`, `le_minimaxExcess`, `minimaxExcess_le` | the barrier is compared with the limiting cost directly. The minimum over the region is not introduced |

### Section 5, the leading eigenvalues

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| 1/k ≤ u_i < 1 | proved | `leading_ge`, `leading_lt_one`, `leading_eigen_cost` | the same |
| (13), and the comparison of the prefix sums | replaced | `sum_log_rest_le`, `leading_eigen_cost` | ∑ log v_ν ≤ (k-1) ∑_i log((1-u_i)/(k-1)), without (13) |
| (14) | proved | `layer_cost` | (14) for the diagonal entries between any two orthonormal families, cut off at 1/k |
| the diagonal matrix with eigenvalues 0.9, 0.6, 0.25, 0.25 | proved | `diagonal_violates_prefix_bound` | it is positive definite with trace 2, and 0.25 > 1 - 0.9 |

### Section 6, the deterministic minimum

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| ∏ t_i ≤ ∏∏ u_{ji} by exterior powers | replaced | `exists_singular_bound` | numbers t_i ≥ 0, each at most a product of diagonal entries, with ∑ (1-t_i)² ≤ ‖I - M‖_F². In the proof they are the singular values of M |
| ψ is nondecreasing and convex | proved | `rateMax_mono`, `rate_exp_convex` | the same, above the constant part for the convexity |
| (16) | proved | `exists_rates_le_meanLoss` | rates r_i with the mean bounded by the determinants and average cost at most f at the uniform point |
| the diagonal matrices satisfy every subset constraint | proved | `log_group_le`, `exists_diagonal_gram` | the same |
| the entry of M_p lies between u_i^L and 1 | proved | `meanMap_diagGram`, `pow_le_mean_corrChain` | the same, by Chebyshev's inequality, with u_i^L as an explicit number. That it is the entry at the uniform point is not stated |
| (15) | replaced | `exists_rates_le_meanLoss`, `exists_diagonal_gram` | the two inequalities behind (15). The number V_d is not defined |

### Section 7, evaluation and thresholds

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| J_k' and h' | proved | `hasDerivAt_rate`, `hasDerivAt_cost` | the same |
| J_k is an increasing bijection, h decreases strictly | proved | `rate_bijective`, `cost_strictAntiOn` | the same |
| the limits of h' at 0 and ∞ | replaced | `exists_speed_gt`, `exists_speed_lt` | h' takes values below every bound near 0, and values above every negative number near ∞ |
| the sign of h'' is the sign of D_{k,L} | replaced | `hasDerivAt_logSpeed` | the derivative of log(-h') in u is -D/u. The second derivative h'' is not stated |
| D_{k,L} is convex, positive near both ends, and monotone in k and L | proved | `turn_convexOn`, `turn_pos_of_near`, `turn_anti_models`, `turn_anti_depth` | the same, without strictness |
| the two tables of certificates | replaced | `turn_two_six_pos`, `turn_three_four_pos`, `turn_four_three_pos`, `turn_eleven_two_pos`, `exists_turn_neg` | positivity for the four pairs of the first table, and a negative value from the threshold depth on. The margins 1/200 and 1/100 are not stated |
| the threshold table | proved | `turn_pos`, `exists_turn_signs` | the same |
| the pair with a common tangent | replaced | `exists_bitangent`, `bitangent_unique` | existence and uniqueness by supporting lines |
| the chord is below h, and the formula for C_{k,L} | proved | `bitangent_lt`, `envelope_shape` | the same |
| C_{k,L} decreases strictly | proved | `envelope_strictAntiOn` | the same |
| C ≤ V_d ≤ C + 1/d | proved | `envelope_le_mean`, `exists_rates` | both inequalities, for averages of d costs |
| both quantitative barrier claims | proved | `abs_minimax_sub_envelope_le`, `joint_matching_event` | the same |
| the inverse at k = 2 | proved | `rateInv_two` | the same |
| strict growth in k | proved | `rate_strictMono_models`, `cost_lt_of_lt`, `envelope_strictMonoOn_models` | the same |

### Section 8, three midpoints

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| a midpoint sees only its two models | proved | `meanLoss_restrict`, `meanLoss_midpoint` | the same |
| (17), and convergence of the pair costs to ρ | replaced | `pair_cost_ge` | if the midpoint loss is below C_{2,L}(ρ - δ), each pair cost is at least ρ - Lδ |
| the Schur complement bound for C - AᵀB | proved | `partial_corr_le`, `region_partial_corr_le` | the same |
| ‖B‖_F/√d → 0 | replaced | `far_corr_le`, `far_block_le` | an explicit bound for ‖B‖_F² by a bound for the two excesses, a bound for one pair cost, and a cutoff |
| telescoping against zero cross blocks | replaced | `chainPart_error`, `midpoint_loss_ge` | an explicit lower bound for the midpoint loss |
| the positive gap | proved | `pair_gap`, `joint_matching_event` | one ε for every d ≥ 1, halved in the final theorem |

The limit in probability in the statement follows from `joint_matching_event`
(`simplex_matching_limit`, `two_model_limit`). That the minimum over the labelings and the maximum
over the coefficients are attained is `minimax_attained`.
