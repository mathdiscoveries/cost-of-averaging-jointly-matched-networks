# Prior work

Searches were made on 27 December 2026 in arXiv, DataCite, OEIS, Google Scholar, CORE, Hexagon and by
web search. Queries combined linear mode connectivity with permutations, dropout, deep linear
networks, several models and minimax loss, and multivariate covering with matchings of random
codebooks. Seminar notes, private manuscripts and print-only books were not searched. Screening
used abstracts and selected theorem sections where available. The two hypergraph articles by
Pippenger–Spencer and Ehard–Glock–Joos were compared by abstract. No result matching the joint limit
in `target.md` was identified.

## Averaging networks after relabeling hidden units

| Work | What it treats | Difference from the present problem |
|---|---|---|
| [Linear Mode Connectivity between Multiple Models modulo Permutation Symmetries](https://proceedings.mlr.press/v267/ito25a.html) | Relabels several models so that their convex combination has small expected loss over the simplex. Theorem D.1 fixes one model by symmetry, and D.2 estimates a Hessian trace. | The loss is averaged over the coefficients. No worst case over the simplex and no limiting value is given. |
| [Proving Linear Mode Connectivity of Neural Networks via Optimal Transport](https://arxiv.org/abs/2310.19103) | Bounds for two networks. Theorem 5.3 has rows drawn independently from a law with bounded density, and Theorem 5.2 has normal initialization. | Upper bounds for pairs under other sampling laws. Rows of Haar frames lie on spheres and are dependent within a block. |
| [Simultaneous linear connectivity of neural networks modulo permutation](https://arxiv.org/abs/2404.06498) | Separates pairwise connectivity from connectivity with one permutation per network that works for all networks at once, with experiments on three networks. | Empirical for trained networks. No limiting loss. |
| [C²M³: Cycle-Consistent Multi-Model Merging](https://arxiv.org/abs/2405.17897) | An algorithm that aligns the weights of several models with cycle-consistent permutations. | No optimality guarantee for the loss. |
| [Git Re-Basin: Merging Models modulo Permutation Symmetries](https://arxiv.org/abs/2209.04836) | Weight matching for two models, extended to several in Appendix A.10. | Algorithms, with no limiting minimax loss. |
| [The Role of Permutation Invariance in Linear Mode Connectivity of Neural Networks](https://arxiv.org/abs/2110.06296v2) | Theorem 3.1 treats two randomly initialized ReLU networks with one hidden layer. | Two models, one hidden layer, another sampling law. |
| [Analyzing the Role of Permutation Invariance in Linear Mode Connectivity](https://arxiv.org/abs/2503.06001v2) | Two-layer ReLU networks in a teacher-student setting. | Another model and sampling law. |
| [Analysis of Linear Mode Connectivity via Permutation-Based Weight Matching](https://arxiv.org/abs/2402.04051v5) | Weight matching that minimizes the parameter distance of a pair. | Parameter distance of two models. |
| [Wasserstein Barycenter-based Model Fusion and Linear Mode Connectivity of Neural Networks](https://arxiv.org/abs/2210.06671v1) | Layerwise fusion of trained networks by Wasserstein barycenters. | Not a worst-case loss for random frames. |
| [Optimizing Mode Connectivity via Neuron Alignment](https://arxiv.org/abs/2009.02439v2) | Alignment of neurons before a curve is trained. | Curves between two models. |
| [Going Beyond Linear Mode Connectivity: The Layerwise Linear Feature Connectivity](https://arxiv.org/abs/2307.08286v2) | Linear connectivity of features, with experiments. | No limiting loss. |
| [Understanding Mode Connectivity via Parameter Space Symmetry](https://arxiv.org/abs/2505.23681v1) | Curves of minima along continuous symmetries. | The curves need not be straight segments between relabeled networks. |
| [Do We Really Need Permutations? Impact of Model Width on Linear Mode Connectivity](https://arxiv.org/abs/2510.08023v3) | Experiments on wide models without permutations. | Empirical. |

Fixing the labels of the first model and sharing labels between several models are not new. Both occur
in the works above.

## Dropout in linear networks

| Work | What it treats | Difference from the present problem |
|---|---|---|
| [On the Implicit Bias of Dropout](https://arxiv.org/abs/1806.09777) | Dropout in linear networks with one hidden layer, and equalization within one solution. | One network, no averaging. |
| [On Dropout and Nuclear Norm Regularization](https://arxiv.org/abs/1905.11887) | The regularizer that dropout induces in deep linear networks, its convex envelope, and dropout optima (Theorems 2.6 and 2.7). | It does not treat combinations of relabeled factorizations of one map. |

## Covering and matching

| Work | What it treats | Difference from the present problem |
|---|---|---|
| [The Multivariate Covering Lemma and its Converse](https://arxiv.org/abs/1508.03349) | Rates at which one can choose one codeword from each of several codebooks with a jointly typical result (Theorem 1). | It selects one tuple. Here all rows have to be matched at once, with an error in operator norm. |
| [Sharp Bounds for Mutual Covering](https://www.researchgate.net/publication/330102355_Sharp_Bounds_for_Mutual_Covering) | One successful pair among independent candidates. | One pair, not a complete matching. |
| [Asymptotic Behavior of the Chromatic Index for Hypergraphs](https://doi.org/10.1016/0097-3165(89)90074-5) | Hypergraphs with small codegrees. | Background for the rounding step. The weighted estimate used here is proved in `proof.md`. |
| [Pseudorandom hypergraph matchings](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/pseudorandom-hypergraph-matchings/AE0DE17C95900E7DD3F221E2C17FE203) | Almost perfect matchings under conditions on degrees and codegrees. | The conditions are assumed there. No region of second moments is described. |
| [A Geometric Theory for Hypergraph Matching](https://core.ac.uk/works/407333983) | Obstructions to perfect matchings in complexes with degree conditions. | No random frames. |
| [The Mean-Field Limit of High-Dimensional Euclidean Matching](https://hexagonmath.org/pdf/2611.00982v2) | Scalar matching cost of random points, with the sample size sent to infinity before the dimension. | Another order of limits, two samples, scalar cost. |
