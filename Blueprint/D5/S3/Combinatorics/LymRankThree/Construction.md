# A balanced tripartite maximal antichain

## Abstract

The balanced tripartite maximal antichain supplies the finite upper bound.

**Definition 1.1 (Pairs within parts and transversal triples).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily`

*Formalization.* `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For index n, split n + 1 vertices into parts of sizes ⌊n/2⌋, ⌊(n + 1)/2⌋ and one. Select pairs within either large part and triples with one vertex from each part.

**Theorem 1.2 (Maximality of the construction).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily_rankThreeMaximal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily_rankThreeMaximal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 2 both large parts are nonempty. A transversal triple contains no selected pair. Every subset either contains a pair within a large part or meets each part at most once and extends to a transversal triple.

**Theorem 1.3 (Finite upper bound).**

Lean statement: `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily_lymWeight_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily_lymWeight_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n ≥ 2 the construction on n + 1 vertices has weight at most 1/2 + 3/(n − 1). If the two large parts have sizes a and b, the pair and triple counts are the sum of the two binomial coefficients a choose 2 and b choose 2, and the product ab, respectively. The pair contribution is at most 1/2 and the triple contribution is at most 3/(n − 1).

## References

- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily`
- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily_lymWeight_le`
- Truth anchor: `D5/S3/Combinatorics/LymRankThree/Construction.balancedFamily_rankThreeMaximal`
- Dependency: [D5/S3/Combinatorics/LymRankThree/Family](Family.md)
