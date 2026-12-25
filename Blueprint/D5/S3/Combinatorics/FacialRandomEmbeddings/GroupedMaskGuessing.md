# Exact grouped physical mask guessing

## Abstract

Exact grouped physical mask guessing

**Theorem 1.1 (Exact weighted-family Bayes guessing optimum).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_weighted_family_bayes_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_weighted_family_bayes_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any nonempty family of feasible latent masks, choose a prior proportional to the actual grouped coefficient powers. The exact physical union likelihood cancels these factors, so the best Bayes success is the sum of weights of reachable unions divided by the family's total weight. A deterministic decoder achieves it and no randomized decoder improves it, whether or not the population law is identifiable.

**Theorem 1.2 (Exact physical prefix obstruction to worst-case success).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_prefix_guess_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_prefix_guess_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any guaranteed exact-guessing success is at most the weighted-family Bayes ratio at each nonempty cutoff of physical mask cardinality. This yields the necessary nested prefix inequalities directly from the grouped union law.

**Theorem 1.3 (Actual compatible allocation yields a guaranteed decoder).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_union_allocation_guarantee`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_union_allocation_guarantee` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any nonnegative union-to-mask allocation supported on allowable containment, with actual union-weight row totals and coefficient-scaled demand at each target mask, produces a normalized decoder attaining the corresponding worst-case success. Zero-weight union rows are handled independently. Constructing the optimal scalar prefix allocation and the coupon-window asymptotics remain separately written mathematics.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_prefix_guess_upper`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_union_allocation_guarantee`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMaskGuessing.actual_weighted_family_bayes_exact`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedMarkUnion](GroupedMarkUnion.md)
