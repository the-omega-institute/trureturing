# Alvir’s Conjecture 11

## Abstract

Two products of prime fields refute Alvir’s Conjecture 11.

**Definition 1.1 (The conjecture).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.claim` (`✓ std3`).

*Citation.* Rachael Alvir (2015). *Zero-Divisor Graphs of Quotient Rings*. DOI: [10.48550/arXiv.1508.02432](https://doi.org/10.48550/arXiv.1508.02432). URL: <https://arxiv.org/abs/1508.02432v1>.

*Commentary.*

For any two commutative rings, the conjecture equates isomorphism of their ordinary zero-divisor graphs with the conjunction of compressed graph isomorphism and equality of the cardinalities of the complements of all zero-divisors. The ordinary graph uses actual nonzero ring elements with a nonzero annihilator. The compressed graph uses their annihilator-equality classes. Edges in both simple graphs join distinct vertices whose representatives multiply to zero. Cardinalities allow infinite rings.

**Theorem 1.2 (Refutation by products of two fields).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.result` (`✓ std3`). ∎

*Resolves.* `Problems/alvir-2015-conjecture-11` (refuted) by `D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"alvir-2015-conjecture-11","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rachael Alvir (2015). *Zero-Divisor Graphs of Quotient Rings*. DOI: [10.48550/arXiv.1508.02432](https://doi.org/10.48550/arXiv.1508.02432). URL: <https://arxiv.org/abs/1508.02432v1>.

*Commentary.*

In a product of two fields, each nonzero zero-divisor lies on exactly one coordinate axis. Each axis gives one annihilator class. The two classes are adjacent, giving an isomorphism to the two-vertex complete graph for each product.

The Type 0 instance of the conjecture is refuted by the products below. Any instance of the conjecture in a pair of carrier universes implies the Type 0 statement by lifting both rings. The ring equivalences preserve ordinary adjacency, annihilator equality, compressed adjacency, and the cardinalities of the complements.

The fields of sizes 3 and 7 give 8 ordinary vertices. The fields of sizes 2 and 13 give 13 ordinary vertices. In both products exactly 12 elements have both coordinates nonzero, so the complements of the zero-divisor sets have the same cardinality. The two compressed graphs are isomorphic through the single edge, while the different ordinary vertex counts rule out ordinary graph isomorphism.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven.result`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroDivisor/RatherProblemOne](RatherProblemOne.md)
