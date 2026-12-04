# Counting exact pair signatures

## Abstract

Counting exact pair signatures.

**Theorem 1.1 (Cliquecount zero).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every vertex set has one clique of size zero.

**Theorem 1.2 (Cliquecount empty).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The empty vertex set has one clique of size zero and none of positive size.

**Theorem 1.3 (Cliquecount succ).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split cliques of size k + 1 on a selected vertex. Those containing it correspond to size-k cliques in its neighborhood within the remaining vertex set.

**Theorem 1.4 (Isclique allowedgraph iff).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.isClique_allowedGraph_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.isClique_allowedGraph_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A subset is a clique in the graph allowing only labels in U exactly when its distinct-pair signature is contained in U.

**Theorem 1.5 (Multiplicity eq card).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.multiplicity_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.multiplicity_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed sum of size-k clique counts over subsets of F equals the number of size-k vertex sets with exact signature F. Alternating binomial cancellation leaves coefficient one exactly on the desired signature.

**Theorem 1.6 (Count at size).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.count_at_size`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.count_at_size` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a subset predicate is classified by its signature at size k, its count at that size is the sum of exact multiplicities over accepted signatures.

**Theorem 1.7 (Count at cutoff).**

Lean statement: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.count_at_cutoff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.count_at_cutoff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite collection of allowed sizes, sum the exact-size counts with the label map and acceptance predicate selected at each size.

## References

- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_empty`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_succ`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.cliqueCount_zero`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.count_at_cutoff`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.count_at_size`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.isClique_allowedGraph_iff`
- Truth anchor: `D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount.multiplicity_eq_card`
