# The bounded multipartite cases

## Abstract

The bounded multipartite cases.

**Theorem 1.1 (Sorting multipartite classes).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.exists_sorted_multipartite_model`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.exists_sorted_multipartite_model` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite complete multipartite graph is isomorphic to one with a finite ordinal in each nonadjacency class and the classes arranged in decreasing order of size. The isomorphism preserves degrees and the adjacent degree-sum condition.

**Theorem 1.2 (Decomposition within the finite bounds).**

Lean statement: `D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.bounded_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.bounded_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the bounded range, a sorted positive part list either has a threshold-preserving vertex deletion or has a checked score certificate. Extend a decomposition after deletion by using the allowed degree of the deleted vertex, or turn the certified scores into an orientation by Hall.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.bounded_decomposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/StarDecompositions/FiniteReduction.exists_sorted_multipartite_model`
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesEight](CertificatesEight.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesFourToSix](CertificatesFourToSix.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/CertificatesSeven](CertificatesSeven.md)
- Dependency: [D5/S3/Combinatorics/Graph/StarDecompositions/Orientations](Orientations.md)
