# A local classification of linear extension orders

## Abstract

Classify weak-inversion orders of finite posets by acyclic orientations of at most three incomparable pairs.

**Theorem 1.1 (Realizing a partial orientation).**

Lean statement: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.allowed_iff_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.allowed_iff_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clarice Andorno and Stephen Lacina (2026). *Structure of linear extensions of posets and lexicographic shelling*. DOI: [10.48550/arXiv.2611.26888](https://doi.org/10.48550/arXiv.2611.26888). URL: <https://arxiv.org/abs/2611.26888v1>.

*Commentary.*

Add the prescribed arcs to the strict poset. Compress intervening strict paths to comparisons of selected endpoints. An acyclic local graph therefore extends to a total order by applying the order-extension theorem to reachability.

**Theorem 1.2 (Reconstructing full orientations).**

Lean statement: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.three_tests_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.three_tests_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clarice Andorno and Stephen Lacina (2026). *Structure of linear extensions of posets and lexicographic shelling*. DOI: [10.48550/arXiv.2611.26888](https://doi.org/10.48550/arXiv.2611.26888). URL: <https://arxiv.org/abs/2611.26888v1>.

*Commentary.*

Use the poset orientation on comparable pairs. A tournament that fails transitivity has a directed triangle, whose edges use at most three incomparable-pair coordinates. Its prescribed arcs cannot occur together.

**Theorem 1.3 (Inversions and adjacent swaps).**

Lean statement: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.weak_le_iff_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.weak_le_iff_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clarice Andorno and Stephen Lacina (2026). *Structure of linear extensions of posets and lexicographic shelling*. DOI: [10.48550/arXiv.2611.26888](https://doi.org/10.48550/arXiv.2611.26888). URL: <https://arxiv.org/abs/2611.26888v1>.

*Commentary.*

The order is inclusion of value inversions relative to the reference extension. An increasing adjacent swap reverses one incomparable pair in reference order. A source-adjacent pair reversed by the target exists whenever the orders differ, since adjacent comparisons generate the source total order.

**Theorem 1.4 (Cover graph distance).**

Lean statement: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.weakGraph_dist`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.weakGraph_dist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clarice Andorno and Stephen Lacina (2026). *Structure of linear extensions of posets and lexicographic shelling*. DOI: [10.48550/arXiv.2611.26888](https://doi.org/10.48550/arXiv.2611.26888). URL: <https://arxiv.org/abs/2611.26888v1>.

*Commentary.*

Each step changes one bit. Repeatedly reversing an adjacent pair on which the orders disagree gives a walk with length equal to the Hamming distance. Massow's Lemma 2.2 gives the corresponding graph distance result.

**Theorem 1.5 (Classification by local tests).**

Lean statement: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.orderIso_iff_preservesTests`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.orderIso_iff_preservesTests` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Clarice Andorno and Stephen Lacina (2026). *Structure of linear extensions of posets and lexicographic shelling*. DOI: [10.48550/arXiv.2611.26888](https://doi.org/10.48550/arXiv.2611.26888). URL: <https://arxiv.org/abs/2611.26888v1>.

*Commentary.*

For each upward cover, the extensions closer to its upper endpoint are exactly the extensions with the flipped bit equal to one. Every coordinate occurs on a cover. Order isomorphisms permute these oriented semicubes and preserve the local tests. Conversely, a permutation of coordinates preserving the tests transports the full extension vectors and preserves inclusion. The test graphs have at most six endpoints. The result allows equal references and an empty coordinate set. For Question 1.1, apply Lacina's Theorem 6.6 externally via the maximal chain's label word. The Lean theorem concerns the weak-inversion orders.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.allowed_iff_extension`
- Truth anchor: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.orderIso_iff_preservesTests`
- Truth anchor: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.three_tests_iff`
- Truth anchor: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.weakGraph_dist`
- Truth anchor: `D5/S3/Combinatorics/Poset/LinearExtensionInversionClassification.weak_le_iff_swap`
