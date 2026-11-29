# The algebraic Kummer coordinate bridge

## Abstract

Kummer coordinates from the canonical map of a cyclically graded algebra.

This result works with a field K, a nontrivial commutative K-algebra T, and an internal ZMod n-grading. The degree-zero component is assumed to consist of scalar elements. The canonical component at degree one multiplies the first factor by the degree-one projection of the second factor. A tensor whose image under this component is one is the algebraic sum-of-products witness.

The construction is independent of fppf cohomology. It does not convert an arbitrary fppf torsor or central extension into the grading hypotheses. The Kummer sequence provides the motivating geometric context, while the formal result begins after the grading and canonical-map data have been supplied.

**Theorem 1.1 (The coaction canonical map).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalMap`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalMap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The grading coaction sends a degree-i element to that element tensored with the i-th basis element of the cyclic group algebra. The canonical map multiplies the first tensor factor with this coaction.

**Theorem 1.2 (A degree component of the canonical map).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalComponent`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalComponent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For i in ZMod n, canonicalComponent i maps T tensor_K T to T by multiplying the first factor with the degree-i component of the second factor.

**Theorem 1.3 (A cyclic graded algebra has Kummer coordinates).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.exists_kummer_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.exists_kummer_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Assume every degree-zero element is the image of a scalar and the degree-one canonical map has a preimage of one tensored with the degree-one basis element. Then there are a unit s in K, a homogeneous unit u in degree one, and a K-algebra equivalence from AdjoinRoot (X^n - C s) to T. The equivalence sends the adjoined root to u, u^n is the scalar image of s, and every degree-i component is the image of the K-span of the i.val-th power of the adjoined root. The argument includes n = 1 and does not assume separability or invertibility of n.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalComponent`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalMap`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.exists_kummer_coordinate`
