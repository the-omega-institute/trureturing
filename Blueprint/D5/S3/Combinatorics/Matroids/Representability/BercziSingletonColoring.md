# Coherent Two-Coloring of Simple Binary Matroids

## Abstract

A rank-six simple binary matroid has separately two-colorable singleton deletions and no coherent two-coloring.

**Definition 1.1 (The two-color singleton implication).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.claim`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.claim` (`✓ std3`).

*Citation.* Kristóf Bérczi; Karthekeyan Chandrasekaran; Tamás Király; Daniel P. Szabo (2026). *Coherent Colorings of Matroids*. URL: <https://arxiv.org/abs/2612.26857v1>.

*Commentary.*

For every finite ground set and every finite-dimensional family of distinct nonzero columns over the field of two elements, choose distinct marks x and y. If each singleton deletion has a partition into two linearly independent classes, the claim asks for a partition of the entire ground set whose two classes are linearly independent after either erasure. A finite binary representation can use coordinates in its column span. For coincident marks, the single deletion coloring suffices.

**Theorem 1.2 (A rank-six refutation).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.result` (`✓ std3`). ∎

*Resolves.* `Problems/berczi-et-al-2026-simple-binary-singletons` (refuted) by `D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"berczi-et-al-2026-simple-binary-singletons","declaration_gid":"D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kristóf Bérczi; Karthekeyan Chandrasekaran; Tamás Király; Daniel P. Szabo (2026). *Coherent Colorings of Matroids*. URL: <https://arxiv.org/abs/2612.26857v1>.

*Commentary.*

The thirteen labels are 1, 2, 4, 7, 8, 11, 13, 15, 16, 17, 32, 33, and 48. Their six bits are binary coordinates. The deleted labels are 1 and 15. Each deletion partitions into two independent six-element sets.

The smaller class of a coherent coloring would have six elements and avoid both marks. Binary linear independence is equivalent to having nonzero XOR on every nonempty subset. Kernel reduction rules out all 462 candidates for the smaller class by checking it and both deletions of its complement.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.claim`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/BercziSingletonColoring.result`
