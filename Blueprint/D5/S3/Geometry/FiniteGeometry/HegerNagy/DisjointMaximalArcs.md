# Héger–Nagy Conjecture 4.5

## Abstract

Every Desarguesian projective plane of even order at least 16 contains two disjoint maximal degree-four arcs.

**Theorem 1.1 (Two disjoint maximal arcs in every even order).**

$$\forall F \in \operatorname{FiniteFields}, q = |F| \land \operatorname{Even}\left(q\right) \land q \ge 16 \Rightarrow \exists A,B \subseteq \operatorname{PG}\left(2, F\right), \operatorname{MaximalFourArc}\left(A\right) \land \operatorname{MaximalFourArc}\left(B\right) \land \operatorname{Disjoint}\left(A, B\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs.conjecture45` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tamás Héger and Zoltán Lóránt Nagy (2025). *Avoiding Secants of Given Size in Finite Projective Planes*. DOI: [10.1002/jcd.21968](https://doi.org/10.1002/jcd.21968). URL: <https://arxiv.org/abs/2409.14213v1>.

*Commentary.*

Write the field order as 2^m. At m=4 a projectivity separates two copies of a 52-point arc. For 5≤m≤15 use the checked binary translation data. For m≥16 the character-sum estimate supplies translation data uniformly. Each arc has 3q+4 points and meets every line in zero or four points.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs.conjecture45`
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates](BinaryCertificates.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction](ProjectiveConstruction.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence](TranslationExistence.md)
