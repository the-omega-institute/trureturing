# Héger–Nagy Conjecture 4.5

## Abstract

Every Desarguesian projective plane of even order at least 16 contains two disjoint maximal degree-four arcs.

**Theorem 1.1 (Two disjoint maximal arcs in every even order).**

$$\forall F\in \operatorname{FiniteFields}, (\operatorname{Even}\left(\operatorname{natCard}\left(F\right)\right) \land 16\le \operatorname{natCard}\left(F\right)) \Rightarrow (\exists A, B\subseteq PG\left(2, \operatorname{natCard}\left(F\right)\right), \operatorname{ncard}\left(A\right)=3\cdot \operatorname{natCard}\left(F\right)+4 \land \operatorname{ncard}\left(B\right)=3\cdot \operatorname{natCard}\left(F\right)+4 \land \operatorname{Disjoint}\left(A, B\right) \land (\forall L\in \operatorname{Subspaces}\left(F, F^{3}\right), \operatorname{finrank}\left(F, L\right)=2 \Rightarrow (\operatorname{ncard}\left(\operatorname{inter}\left(A, PG\left(F, L\right)\right)\right)\in \{0, 4\} \land \operatorname{ncard}\left(\operatorname{inter}\left(B, PG\left(F, L\right)\right)\right)\in \{0, 4\})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs.conjecture45` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tamás Héger and Zoltán Lóránt Nagy (2025). *Avoiding Secants of Given Size in Finite Projective Planes*. DOI: [10.1002/jcd.21968](https://doi.org/10.1002/jcd.21968). URL: <https://arxiv.org/abs/2409.14213v1>.

*Commentary.*

For q equal to the natural cardinality of the finite field F, PG(2,q) is the Desarguesian plane of one-dimensional F-subspaces of F³. For each rank-two F-subspace L, PG(F,L) is the set of points contained in L. ncard is ordinary finite cardinality here. At order 16 a projectivity separates two 52-point arcs. Héger and Nagy credit the order-16 existence result to Hamilton, Stoichev and Tonchev. The proof uses checked binary translation data for exponents 5 through 15 and the uniform character-sum estimate for exponents at least 16.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/DisjointMaximalArcs.conjecture45`
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates](BinaryCertificates.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction](ProjectiveConstruction.md)
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence](TranslationExistence.md)
