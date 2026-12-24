# The converse in Question 8.9 fails

## Abstract

The dual of an EL-shellable TN-poset need not be UMEL-shellable.

**Definition 1.1 (The proposed converse).**

Lean statement: `D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.claim`

*Formalization.* `D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.claim` (`✓ std3`).

*Citation.* Basile Coron, Luis Ferroni, and Shiyue Li (2025). *Chow polynomials of rank-uniform labeled posets*. URL: <https://arxiv.org/abs/2511.13819v2>.

*Commentary.*

The closed Lean claim quantifies over finite bounded graded posets with carriers and linearly ordered label types in Type 0. If P admits an EL cover labeling and is a TN-poset, the claim asserts that its order dual admits a UMEL cover labeling. Finite carriers and the finitely many used cover labels admit renumberings preserving order and equality. The obstruction proof also excludes label types in arbitrary universes.

**Theorem 1.2 (The dual of Al Aithan’s Figure 12 gives a counterexample).**

Lean statement: `D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/coron-ferroni-li-2025-question-8-9-converse` (refuted) by `D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"coron-ferroni-li-2025-question-8-9-converse","declaration_gid":"D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Basile Coron, Luis Ferroni, and Shiyue Li (2025). *Chow polynomials of rank-uniform labeled posets*. URL: <https://arxiv.org/abs/2511.13819v2>.

*Acknowledgement.* Hadi Al Aithan (2026). *An EL-shellable rank-uniform poset that is not UMEL-shellable*. URL: <https://arxiv.org/abs/2609.30323v1>.

*Commentary.*

Take P to be the order dual of S in Al Aithan’s Figure 12. The four coatoms of P cover atoms 123, 345, 456 and 678 respectively. Label the covers from bottom by their atom indices and the covers to top by 1. Give the four ordered triples of middle covers the respective label words (1,1,1), (9,1,1), (9,2,1) and (9,1,1). The interval check gives an EL labeling. The lower Whitney rows are (1,0,0,0), (1,1,0,0), (1,3,1,0) and (1,8,4,1). Every increasing-index minor is nonnegative.

Al Aithan’s Claim 5.1 supplies the obstruction on S. The two-chain intervals fix the strict order of the competing first labels. The two forced descending labels above the inner atom must be distinct. If they tied, both would be minimum outgoing labels, contrary to the uniqueness of the minimum outgoing edge for an EL labeling. At one of the two ends of the diagram an earlier bottom label has two descents and a later label has one, contradicting monotonicity.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation.result`
- Dependency: [D5/S3/Combinatorics/Poset/UMEL/Shellability](Shellability.md)
