# Cycle-space Walsh readout

## Abstract

An integer absolute readout detects the cubic Eulerian endpoint, and local Fisher ports encode even incidence.

**Theorem 1.1 (Identify cubic Eulerian endpoint complements).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicEndpoint_iff_oneFactor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicEndpoint_iff_oneFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a cubic bipartite graph with equally many vertices on both sides, an even-incidence edge set reaches twice the side size exactly when its complement has degree one on both sides. The proof uses degree budgets for every fiber and treats edge sets without assuming existence of a matching.

**Theorem 1.2 (Count cubic matching complements in a single readout).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicOneReadout`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicOneReadout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any supplied enumeration of even-incidence edge sets the cubic endpoint is separated by at least two integer units from all other levels. The affine offset one above the endpoint makes the absolute moment equal the signed first moment plus twice the endpoint count. This theorem does not assert an evaluation complexity class or construct the Bell operator.

**Theorem 1.3 (Match the uncovered ports of a Fisher triangle uniquely).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.portPair_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.portPair_unique` (`✓ std3`). ∎

*Citation.* Michael E. Fisher (1966). *On the Dimer Solution of Planar Ising Models*. DOI: [10.1063/1.1704825](https://doi.org/10.1063/1.1704825). URL: <https://electronicsandbooks.com/edt/manual/Magazine/J/Journal%20of%20Mathematical%20Physics/PDF/V07/JMP1966V07N10.pdf#page=31>.

*Commentary.*

Section 3, page 1779, Figure 5 gives the degree-three case. A polygon bond leaves the corresponding external dimer bond unoccupied, so zero uncovered ports select the empty internal matching and two select the edge joining them. The declaration establishes this local completion rule.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicEndpoint_iff_oneFactor`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.cubicOneReadout`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/CycleWalsh.portPair_unique`
