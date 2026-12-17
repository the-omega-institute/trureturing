# The ordered integral cokernel

## Abstract

Tree-triangle filling reduces the quotient calculation to ordered two-cycles.

**Definition 1.1 (The integral presentation).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.Cokernel`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.Cokernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Quotient the ordered two-chains by the sum of the chosen triangle submodule and the range of the boundary from ordered three-chains.

**Theorem 1.2 (Cycle representatives).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cyclesToCokernel_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cyclesToCokernel_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the chosen submodule fills every two-chain boundary, subtract a filling from a representative. This gives a two-cycle with the same class.

**Definition 1.3 (The zero module).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cokernelEquivZero`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cokernelEquivZero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

If the quotient map factors through the boundary to edges, it vanishes on all cycle representatives. The cokernel is integrally linearly equivalent to the one-element module.

**Definition 1.4 (The integer module).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cokernelEquivInt`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cokernelEquivInt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A detector vanishing on the relations and evaluating to one on a chosen cycle descends to the cokernel. If the difference between the quotient map and the detector times the cycle class factors through the boundary, the descended detector and integer multiples of the cycle class are inverse.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.Cokernel`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cokernelEquivInt`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cokernelEquivZero`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.cyclesToCokernel_surjective`
- Dependency: [D5/S3/Geometry/SimplicialPersistence/OrderedChains](../../../Geometry/SimplicialPersistence/OrderedChains.md)
