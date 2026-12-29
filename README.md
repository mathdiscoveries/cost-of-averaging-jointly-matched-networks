# The cost of averaging jointly matched networks

A Lean 4 formalization. All 8 statements in `Challenge.lean` are proved, without extra hypotheses.

How small can the worst excess dropout loss per input dimension be if one labeling must serve every convex weight average? For the independent networks below we prove the limit in probability of this minimax value.

**Setting.** Fix integers k, L ≥ 2 and real a, ρ > 0. The input and output dimension is d.
Each of the L hidden layers in each network stacks c = ⌈exp(ρd)⌉ Haar orthogonal d × d
blocks. All kLc draws are independent. Relabel the rows by ordinary or signed permutations,
fixing the first network. For the resulting stacks Hⱼ the weights are H₁, HⱼHⱼ₋₁ᵀ/c
for 2 ≤ j ≤ L, and gH_Lᵀ/c with g = (c/(c+a))^L.

The loss is the expected squared Frobenius error from the identity. Independent dropout
masks take the value 1 + a with probability 1/(1 + a) and zero otherwise. Each network
has unmasked product gI and loss d(1 − g). For labels P and a probability vector p, let
E(P, p) be the loss of the weight average with coefficients p, minus d(1 − g), divided by d.
The *barrier* is min_P max_p E(P, p).

**The limiting value.** For 1/k ≤ u < 1 let

    J_k(u) = −( log(ku) + (k−1) log(k(1−u)/(k−1)) ) / (2(k−1)),    h(r) = (1 − J_k⁻¹(r)^L)²,

and let C_(k,L)(ρ) be the least average ∑ θ_i h(r_i) over finitely many rates r_i ≥ 0 with probability
weights θ_i and mean ∑ θ_i r_i ≤ ρ.

* **The barrier.** It tends to C_(k,L)(ρ) in probability. For each sufficiently large d, it is within
  K √(log d / d) of this value with probability at least 1 − e^(−d³). This holds for ordinary permutations and for
  permutations with signs. Testing only the uniform average gives the same limit.
* **More networks cost more.** C_(k,L)(ρ) increases strictly with k.
* **Unequal allocations.** C_(k,L) = h on [0, ∞) when L is below 7, 5, 4 for k = 2, 3, 4, below 3 for
  5 ≤ k ≤ 11, and below 2 for k ≥ 12. From this depth on, C_(k,L) is a chord of h on exactly one
  interval, strictly below h there, and equal to h elsewhere.
* **Pairs are not independent.** For k ≥ 3, on the same event every shared labeling has an excess
  of at least C_(2,L)(ρ) + ε at some midpoint among the first three networks, for a fixed ε > 0.
  The lower bound therefore holds for the barrier over all averages of at most two networks.

The theorem is about this random model with width exponential in d. It says nothing about trained or
nonlinear networks, and it does not give the exact barrier for pairwise averages.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## What is proved

| Theorem in `Challenge.lean` | Content | Proof in `SharpLossBarrierAveragingAnyFixedNumberJointly/` |
|---|---|---|
| `simplex_matching_limit` | the barrier over all probability vectors tends to C_{k,L}(ρ) in probability, for both classes of relabelings, and the limit increases strictly with the number of networks | `Main.lean` |
| `joint_matching_event` | on one event of probability at least 1 − e^(−d³): the rate K √(log d / d), the same rate when only the uniform average is tested, the matrices of the joint matchings, and the gap for pairwise averages | `Main.lean` |
| `two_model_limit` | two networks: the limit, and J_2⁻¹(r) = (1 + √(1 − e^(−2r)))/2 | `Main.lean` |
| `rate_bijective` | J_k is an increasing bijection from [1/k, 1) onto [0, ∞) | `Rate.lean` |
| `envelope_shape` | for which depths unequal allocations help, and the shape of C_{k,L} | `Envelope.lean` |
| `vertex_networks` | every single network has unmasked product g I and loss d(1 − g) | `Vertex.lean` |
| `minimax_attained` | the minimum over relabelings and the maximum over averaging weights are attained | `Attained.lean` |
| `isCompact_univ_orthogonalGroup` | O(d) is compact, which is used to define its Haar probability measure | `Defs.lean` |

## How the proof goes

* **Normalized excess and Gram matrices.** The excess loss per input dimension E(P, p) differs by at most 6La/c from f_p, the squared Frobenius distance of the normalized unmasked transfer from the identity divided by d. This function uses one kd × kd Gram matrix S per layer.
* **Which matrices occur.** Up to O(√(log d / d)) in operator norm, they are the positive definite matrices S
  with identity diagonal blocks and −log det S_A ≤ 2d(|A| − 1)ρ for every set A of at least two networks.
  One inclusion counts tuples of rows with a large Gaussian likelihood. The other draws tuples with a
  tilted weight and rounds the fractional matching to permutations.
* **The deterministic problem.** For the uniform average the d largest eigenvalues of each S/k give a lower bound on f_p in terms of rates with mean at most ρ. Section 6 of the written proof defines V_d as the minimum average cost of d nonnegative rates with mean at most ρ. The minimizing rates determine a single diagonal cross-correlation block used for every pair of distinct networks in every layer. This construction gives f_p ≤ V_d for all p, with equality at the uniform average. At a vertex f_p = 0.
* **Three pairs.** If all pairs among three networks used nearly their full budget, two of the networks
  would be nearly uncorrelated, and their midpoint would have a larger loss.

No external result is assumed. The rounding step is a random greedy argument for weighted
edges, proved here in full. The edge coloring result of Pippenger and Spencer (1989) motivates the use
of small codegrees, and no result of that paper is used in the proof.

## Files

* `Challenge.lean`: the definitions and the 8 statements, importing only Mathlib.
* `Solution.lean`: imports the library, to be compared with `Challenge.lean`.
* `SharpLossBarrierAveragingAnyFixedNumberJointly/`: the library. `Defs.lean` has the definitions.
* `SharpLossBarrierAveragingAnyFixedNumberJointly/Sanity.lean`: tests of the definitions, and values
  that satisfy the hypotheses of the theorems.
* `SharpLossBarrierAveragingAnyFixedNumberJointly/Verify.lean`: prints the axioms of the proved
  theorems.
* `sources/`: the statement, the written proof, the search log and an account of how the Lean proof
  differs from the written one.

## Build

Lean and Mathlib are both at `v4.35.0`.

```
lake exe cache get
lake build
lake build SharpLossBarrierAveragingAnyFixedNumberJointly.Verify
```

The proved theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The only
uses of `sorry` are the statements in `Challenge.lean`.

## Author and license

Tyler B. Hughes. Apache License 2.0, see `LICENSE`. Archive page: <https://mathdiscoveries.org/results/cost-of-averaging-jointly-matched-networks>

## Related formalizations

* **The exponent at which Schatten-norm steepest descent on deep linear networks attains its speed limit**,
  companion work by the same author, not public yet.
  Its written proof has the comparison of partial products of singular values that the lower bound in `sources/proof.md`
  follows. The Lean proof here does not state this comparison. It reaches the lower bound by
  another argument, and no code is shared.

Juan Pablo Traverso Gianini has formalized [Pippenger–Spencer edge coloring](https://github.com/jtraverso/pippenger-spencer) and [pseudorandom hypergraph matchings](https://github.com/jtraverso/pseudorandom-hypergraph-matchings) in Lean 4. Here the rounding estimate controls the errors in individual edge probabilities for a prescribed fractional matching, including its missing mass.

## Prior Work and Antecedents

- **Nicholas Pippenger and Joel Spencer**, *"Asymptotic Behavior of the Chromatic Index for Hypergraphs"* (`https://doi.org/10.1016/0097-3165(89)90074-5`) — Fixed-uniformity, almost regular hypergraphs with maximum codegree negligible compared with maximum degree have chromatic index asymptotic to maximum degree. This result motivates the use of small codegrees here. Our rounding lemma controls weighted edge marginals in complete multipartite hypergraphs by a direct argument and uses no edge coloring theorem. The paper was compared by its abstract alone.
- **Akira Ito, Masanori Yamada, and Atsutoshi Kumagai**, *"Linear Mode Connectivity between Multiple Models modulo Permutation Symmetries"* (`https://proceedings.mlr.press/v267/ito25a.html`) — Relabels several models so that their convex combinations have small average loss over the simplex. The worst case over the simplex, which simplex_matching_limit determines for a random linear model, is not treated.
- **Ekansh Sharma, Devin Kwok, Tom Denton, Daniel M. Roy, David Rolnick, and Gintare Karolina Dziugaite**, *"Simultaneous linear connectivity of neural networks modulo permutation"* (`https://arxiv.org/abs/2404.06498`) — Separates pairwise connectivity from connectivity with one permutation per network that works for all networks at once, with experiments on three networks. The gap for k >= 3 in joint_matching_event shows a difference between the two for a random linear model.
- **Damien Ferbach, Baptiste Goujaud, Gauthier Gidel, and Aymeric Dieuleveut**, *"Proving Linear Mode Connectivity of Neural Networks via Optimal Transport"* (`https://arxiv.org/abs/2310.19103`) — Upper bounds for the barrier of two networks whose rows are independent. Here the rows come from Haar-random orthogonal matrices, and the exact limit is proved for any fixed number of networks.
- **Samuel K. Ainsworth, Jonathan Hayase, and Siddhartha Srinivasa**, *"Git Re-Basin: Merging Models modulo Permutation Symmetries"* (`https://arxiv.org/abs/2209.04836`) — Algorithms that match the units of two or more trained models. No limiting loss is stated.
- **Donato Crisostomi, Marco Fumero, Daniele Baieri, Florian Bernard, and Emanuele Rodolà**, *"$C^2M^3$: Cycle-Consistent Multi-Model Merging"* (`https://arxiv.org/abs/2405.17897`) — An algorithm that aligns several models with cycle-consistent permutations. The labelings here, with one permutation per model and layer, have this consistency.
- **Rahim Entezari, Hanie Sedghi, Olga Saukh, and Behnam Neyshabur**, *"The Role of Permutation Invariance in Linear Mode Connectivity of Neural Networks"* (`https://arxiv.org/abs/2110.06296`) — Treats two randomly initialized ReLU networks with one hidden layer, and conjectures that at sufficient width any two solutions in a set of high SGD probability have an approximately zero barrier after a suitable permutation.
- **Keyao Zhan, Puheng Li, and Lei Wu**, *"Analyzing the Role of Permutation Invariance in Linear Mode Connectivity"* (`https://arxiv.org/abs/2503.06001`) — Studies the barrier of two-layer ReLU networks in a teacher-student setting.
- **Akira Ito, Masanori Yamada, and Atsutoshi Kumagai**, *"Analysis of Linear Mode Connectivity via Permutation-Based Weight Matching: With Insights into Other Permutation Search Methods"* (`https://arxiv.org/abs/2402.04051`) — Studies relabelings that minimize the distance between the parameters of two models.
- **Poorya Mianjy, Raman Arora, and Rene Vidal**, *"On the Implicit Bias of Dropout"* (`https://arxiv.org/abs/1806.09777`) — Dropout in a single linear network with one hidden layer.
- **Poorya Mianjy and Raman Arora**, *"On Dropout and Nuclear Norm Regularization"* (`https://arxiv.org/abs/1905.11887`) — The regularizer that dropout induces in a single deep linear network. Averages of several networks are not treated.
- **Parham Noorzad, Michelle Effros, and Michael Langberg**, *"The Multivariate Covering Lemma and its Converse"* (`https://arxiv.org/abs/1508.03349`) — Rates at which one jointly typical tuple can be chosen from several codebooks. Its conditions are on every subset of the codebooks, as in gramRegion. Part 3 of joint_matching_event matches all rows at once.
- **Jingbo Liu, Mohammad Hossein Yassaee, and Sergio Verdú**, *"Sharp Bounds for Mutual Covering"* (`https://doi.org/10.1109/TIT.2019.2919720`) — Bounds for finding one good pair among independent candidates. Preprint arXiv:1901.00179.
- **Stefan Ehard, Stefan Glock, and Felix Joos**, *"Pseudorandom hypergraph matchings"* (`https://doi.org/10.1017/S0963548320000280`) — Almost perfect matchings with pseudorandom edge counts in nearly regular hypergraphs with small codegrees. The rounding step here is a weighted statement for complete k-partite hypergraphs.
- **Tyler B. Hughes**, *"The exponent at which Schatten-norm steepest descent on deep linear networks attains its speed limit"* (companion work, not public yet) — The written lower bound follows its comparison of partial products of singular values and the summation argument after it. The Lean does not state this comparison. It reaches the lower bound by an argument of its own. The proof of exists_singular_bound uses the Gram-Schmidt process to bound each singular value separately by a product of diagonal entries, one from each layer. In exists_rates_le_meanLoss, convexity of the rate in the logarithm then gives d rates whose mean is bounded by the determinants of the Gram matrices and whose average cost is at most the loss of the uniform average. This lower bound is used in simplex_matching_limit, joint_matching_event and two_model_limit. No code is shared.
- **N. Joseph Tatro, Pin-Yu Chen, Payel Das, Igor Melnyk, Prasanna Sattigeri, and Rongjie Lai**, *"Optimizing Mode Connectivity via Neuron Alignment"* (`arXiv:2009.02439`) — Background prior-work reference surfaced in litsearch.
- **Aditya Kumar Akash, Sixu Li, and Nicolás García Trillos**, *"Wasserstein Barycenter-based Model Fusion and Linear Mode Connectivity of Neural Networks"* (`arXiv:2210.06671`) — Background prior-work reference surfaced in litsearch.
- **Zhanpeng Zhou, Yongyi Yang, Xiaojiang Yang, Junchi Yan, and Wei Hu**, *"Going Beyond Linear Mode Connectivity: The Layerwise Linear Feature Connectivity"* (`arXiv:2307.08286`) — Background prior-work reference surfaced in litsearch.
- **Bo Zhao, Nima Dehmamy, Robin Walters, and Rose Yu**, *"Understanding Mode Connectivity via Parameter Space Symmetry"* (`arXiv:2505.23681`) — Background prior-work reference surfaced in litsearch.
- **Akira Ito, Masanori Yamada, Daiki Chijiwa, and Atsutoshi Kumagai**, *"Do We Really Need Permutations? Impact of Model Width on Linear Mode Connectivity"* (`arXiv:2510.08023`) — Background prior-work reference surfaced in litsearch.

- **Alfred Horn**, *On the Singular Values of a Product of Completely Continuous Operators* (https://doi.org/10.1073/pnas.36.7.374). The written lower bound uses the partial-product inequality for singular values and includes its finite-dimensional exterior-power proof. The Lean proof of simplex_matching_limit instead uses orthogonalization.

- **Akira Ito, Daiki Chijiwa and Atsutoshi Kumagai**, *Permutation-Based Pre-trained Model Merging via Reciprocal Orthogonality* (https://arxiv.org/abs/2611.13016). Merging pretrained models by reciprocal orthogonality, a different objective from the worst dropout loss of a convex combination.

## Notes on the search records and proof comments

At uniform weights, the formula in Section 4 of `sources/proof.md` compresses the product of the layer matrices once. Stack k copies of I_d/√k vertically to form A. The unmasked transfer at uniform weights is g Aᵀ(S_L/k)⋯(S_1/k)A. Compressing each factor separately would insert an extra projection AAᵀ between adjacent layers.

The search log in `sources/litsearch.md` lists the paper on simultaneous linear connectivity (arXiv:2404.06498) once. Screening used abstracts and selected theorem sections where available. The comparisons with Pippenger and Spencer and with Ehard, Glock and Joos rely on their abstracts alone.

* In GaussRadial each ordered pair of distinct coordinates contributes one to the fourth moment of the length. Only the correction to that baseline is diagonal.
* In GaussScore the exponential of the score is the density ratio for positive definite covariance. In GaussTilt failure of the cutoff means that at least one marginal score exceeds its cutoff. In GaussTail the bound on the negative log determinant depends on dimension. The determinant tends to one as t tends to zero at fixed matrix size and fixed covariance.
* In Nibble the ℓ¹ error includes the deficit m − ∑ w_e. Small codegrees alone allow zero weights and error m.
* In Sanity a zero rate budget forces rate zero only at positive weight. In Shape a supporting tangent is guaranteed at positive rates outside the open interval between the contacts, including the contacts themselves.
* In Vertex the moment calculation for the relabeled stacks uses both XᵀX = cI and unit row norms.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
