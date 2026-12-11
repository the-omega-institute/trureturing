# Boolean chain rigidity and weighted Walsh equality

## Abstract

Boolean chain rigidity and weighted Walsh equality

**Theorem 1.1 (The factorially cleared Lubell sum literally counts the chains hit).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.exact_hit_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.exact_hit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact fiber equivalence splits a permutation into its two labeled blocks. Fibers over an antichain are disjoint. Adjacent swaps of positions change just one eligible prefix, which forces all selected ranks to agree when every chain is hit.

**Theorem 1.2 (A saturated weighted Walsh response comes from one full plateau rank).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.weightedWalsh_inverse_plateau`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.weightedWalsh_inverse_plateau` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual unequal-weight shifted readout and independent deletion term reach their parity cap only if their active support is a complete maximizing rank and every residual argument on the rank lies in the closed plateau. No equal-weight assumption is used.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.exact_hit_count`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/BooleanChainRigidity.weightedWalsh_inverse_plateau`
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity](WeightedCircuitParity.md)
