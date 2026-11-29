# The algebraic Kummer coordinate bridge

## Abstract

Kummer coordinates from the canonical map of a cyclically graded algebra.

This result works with a field K, a nontrivial commutative K-algebra T, and an internal ZMod n-grading A for a positive natural number n. The degree-zero component is assumed to consist of scalar elements. The canonical-map hypothesis is that some z in T tensor_K T satisfies canonicalMap A z = (1 : T) tensor_K AddMonoidAlgebra.single (1 : ZMod n) 1. Taking the degree-one coefficient gives canonicalComponent A 1 z = 1 in the codomain T. The same z is thus the algebraic sum-of-products witness.

The construction is independent of fppf cohomology. It does not convert an arbitrary fppf torsor or central extension into the grading hypotheses. The Kummer sequence provides the motivating geometric context, while the formal result begins after the grading and canonical-map data have been supplied.

**Definition 1.1 (The coaction canonical map).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalMap`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The grading coaction sends a degree-i element to that element tensored with the i-th basis element of the cyclic group algebra. The canonical map multiplies the first tensor factor with this coaction.

**Definition 1.2 (A degree component of the canonical map).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalComponent`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalComponent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For i in ZMod n, canonicalComponent A i maps T tensor_K T to T. On a pure tensor, it multiplies the first factor by the degree-i projection of the second factor.

**Theorem 1.3 (A cyclic graded algebra has Kummer coordinates).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.exists_kummer_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.exists_kummer_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For a positive natural number n, assume every degree-zero element is the image of a scalar and some z in T tensor_K T satisfies canonicalMap A z = (1 : T) tensor_K AddMonoidAlgebra.single (1 : ZMod n) 1. Then there are a unit s in K, a homogeneous unit u in degree one, and a K-algebra equivalence from AdjoinRoot (X^n - C s) to T. The equivalence sends the adjoined root to u, u^n is the scalar image of s, and every degree-i component is the image of the K-span of the i.val-th power of the adjoined root. The argument includes n = 1 and does not assume separability or invertibility of n.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalComponent`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.canonicalMap`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/Q43MuTorsorCoordinate.exists_kummer_coordinate`
