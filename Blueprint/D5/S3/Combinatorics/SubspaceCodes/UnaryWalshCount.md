# Unary-weight Walsh count readout

## Abstract

Unary-weight signed readout decodes a level count, and the marked bipartite shell detects perfect matchings.

**Theorem 1.1 (Decode a target multiplicity from one weighted sign readout).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An independent target selector folds by sign reversal. Among the shifted unit-sign tail assignments, only the all-minus assignment contributes the residual carry, and sufficiently spaced nonzero integer shells remain linear. Dividing the aggregate by eight leaves a residue exactly equal to the prescribed level multiplicity.

**Theorem 1.2 (Identify the odd-degree edge shell of a bipartite matching).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.oddEdgeShell_perfectMatching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.oddEdgeShell_perfectMatching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a square bipartite graph a subset with one edge per left vertex on average and positive odd degrees has exactly one edge at every vertex, by counting incidences on both sides. The selector-weight lemma isolates the required shell from the even sector and its complement.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.oddEdgeShell_perfectMatching`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/UnaryWalshCount.unarySingleReadout_count`
