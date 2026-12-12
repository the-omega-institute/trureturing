# The even-seam four-deletion cokernel

## Abstract

For n ≥ 5 with n + t even, where t is 0 for the circular seam and 1 for the Möbius seam, the ordered meeting prism generates the integral four-deletion cokernel for every spanning tree of the auxiliary graph.

**Definition 1.1 (Ordered meeting prism).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.orderedMeetingCycle`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.orderedMeetingCycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Send each signed prism triangle to its increasing generator with the sign of the ordering. In the ordered chain boundary of the meeting prism, the signed oriented edge terms cancel, giving zero.

**Definition 1.2 (Integral majority evaluation).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.orderedMajority`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.orderedMajority` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Extend the majority evaluation linearly from increasing triangles. On the even seam it takes value one on the ordered prism and vanishes on ordered tetrahedron boundaries.

**Definition 1.3 (Integral cokernel equivalence).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.fourDeletionCokernelEquivInt`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.fourDeletionCokernelEquivInt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Solve the edge coboundary equations in reverse collapse order. Each restored triangle determines the correction on its free edge with coefficient plus or minus one. The corrected majority evaluation kills tree triangles and tetrahedron boundaries, and still takes value one on the prism. Subtract the prism class times this detector from the quotient cochain. After repeated-column normalization, the residual cochain has zero prism evaluation and hence an edge primitive. Tree-triangle filling gives a cycle in every quotient class, so the residual is zero on those representatives. The inverse sends an integer to its multiple of the prism class.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.fourDeletionCokernelEquivInt`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.orderedMajority`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.orderedMeetingCycle`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle](FourDeletionOrderedCocycle.md)
