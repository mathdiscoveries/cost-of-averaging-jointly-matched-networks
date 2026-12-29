# Formalization status

**All 8 compared statements are proved, including the auxiliary results. Remaining barriers and external hypotheses are both zero.**

The eight comparisons cover four main statements, including the two-network specialization, and four supporting results.

The written spectral argument follows the partial-product comparison in Tyler B. Hughes,
*The exponent at which Schatten-norm steepest descent on deep linear networks attains its speed limit*,
and proves the needed finite-dimensional case of [Horn’s inequality](https://doi.org/10.1073/pnas.36.7.374)
directly. Lean uses Gram–Schmidt orthogonalization.
The edge coloring result of [Pippenger–Spencer](https://doi.org/10.1016/0097-3165(89)90074-5) motivates
the use of small codegrees in the rounding step, which is proved here by a direct argument.
See the [README](README.md#prior-work-and-antecedents) for the model averaging, dropout and covering
antecedents and the [source list](formalization.yaml).

| Theorem | State | Module |
|---|---|---|
| `simplex_matching_limit` | proved, without extra hypotheses | `Main` |
| `joint_matching_event` | proved, without extra hypotheses | `Main` |
| `two_model_limit` | proved, without extra hypotheses | `Main` |
| `rate_bijective` | proved, without extra hypotheses | `Rate` |
| `envelope_shape` | proved, without extra hypotheses | `Envelope` |
| `vertex_networks` | proved, without extra hypotheses | `Vertex` |
| `minimax_attained` | proved, without extra hypotheses | `Attained` |
| `isCompact_univ_orthogonalGroup` | proved, without extra hypotheses | `Defs` |

`SharpLossBarrierAveragingAnyFixedNumberJointly/Verify.lean` prints the axioms of these theorems and
of every other public theorem declared in the library and in `Sanity.lean`. They use no axioms other
than `propext`, `Classical.choice` and `Quot.sound`. The package uses no `native_decide`.
