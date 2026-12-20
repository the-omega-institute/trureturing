# Unary-weight Walsh count readout

## Abstract

Unary-weight signed readout decodes level counts and counts perfect matchings over the odd-degree shell of a finite bipartite graph.

**Theorem 1.1 (Decode a target multiplicity from one weighted sign readout).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed statistic on the finite input domain admits a sign-reversing bijection. After adding the independent target selector and the shifted unit-sign tail, divide the aggregate by eight and take its residue modulo two to the power k. When the input domain has strictly fewer elements than that modulus, the residue is the exact target multiplicity. The proof applies the integral endpoint identity from CycleWalsh to the unit-sign tail.

**Theorem 1.2 (Count perfect matchings by reading out the edge count).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unaryReadout_bipartite_matchings`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unaryReadout_bipartite_matchings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict the finite sum to subsets of the graph edges with odd degree at every vertex on both sides. With m vertices on each side, the subsets of size m are precisely the perfect matchings by the CycleWalsh degree sum on each side. Divide the unary aggregate over the restricted domain by four and take its residue modulo two to the power k. The residue equals the matching count when the restricted domain has cardinality strictly below the modulus.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unaryReadout_bipartite_matchings`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count`
- Dependency: [D5/S3/Combinatorics/SubspaceCodes/CycleWalsh](CycleWalsh.md)
