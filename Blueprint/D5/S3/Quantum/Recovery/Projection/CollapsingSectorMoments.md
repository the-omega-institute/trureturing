# Actual collapsing-sector moment budgets

## Abstract

CollapsingSectorMoments

**Definition 1.1 (Finite product-vector moment).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.productMoment`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.productMoment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The moment sums products of coordinates across the finite true law on actual labels.

**Definition 1.2 (Literal moment route linked to the same row law).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.LawMomentRoute`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.LawMomentRoute` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A literal price pair retains actual route values and saturation, with its branch sizes, prices, reference, and product moment linked to common row data.

**Theorem 1.3 (Actual separate-sector branch and price budgets).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.literal_sector_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.literal_sector_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonnegative selected-atom summation and literal strict ordered route saturation yield both exact branch-size and price comparisons on any prescribed intermediate sector. The geometric projection supplies the per-atom inequality.

**Theorem 1.4 (Actual sparse co-appearance mixed moment budget).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.literal_sparse_pair_budget`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.literal_sparse_pair_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quadratic selected-atom estimate aggregates only over the specified intermediate co-appearance pairs, then cancels the exact common factor using the literal strict ordered moment equality. Uniform near-isotropy geometry remains the separate written theorem.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.LawMomentRoute`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.literal_sector_budget`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.literal_sparse_pair_budget`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/CollapsingSectorMoments.productMoment`
- Dependency: [D5/S3/Quantum/Recovery/Projection/ReciprocalPlanarAtomArity](ReciprocalPlanarAtomArity.md)
