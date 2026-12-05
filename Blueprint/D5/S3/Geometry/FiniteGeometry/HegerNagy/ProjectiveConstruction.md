# Projective construction of disjoint arcs

## Abstract

Translation and projectivity give two constructions of disjoint maximal arcs in the projective plane over a finite field.

**Definition 1.1 (Coordinate Norm).**

$$\forall F\in \operatorname{Fields}, \forall \delta, x, y\in F, \operatorname{coordinateNorm}\left(\delta, x, y\right)=x^{2}+x\cdot y+\delta\cdot y^{2}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.coordinateNorm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The element represented by (x,y) in a quadratic basis with relative trace one and norm δ has this norm.

**Definition 1.2 (Is Maximal Four Arc).**

$$\forall F\in \operatorname{Fields}, \forall V\in \operatorname{VectorSpaces}\left(F\right), \forall S\subseteq PG\left(F, V\right), \operatorname{IsMaximalFourArc}\left(S\right) \Leftrightarrow (\operatorname{ncard}\left(S\right)=3\cdot \operatorname{natCard}\left(F\right)+4 \land (\forall L\in \operatorname{Subspaces}\left(F, V\right), \operatorname{finrank}\left(F, L\right)=2 \Rightarrow \operatorname{ncard}\left(\operatorname{inter}\left(S, PG\left(F, L\right)\right)\right)\in \{0, 4\}))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.IsMaximalFourArc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

V is an additive commutative group with an F-module structure. PG(F,V) consists of its one-dimensional subspaces, and PG(F,L) denotes the points represented by subspaces of L, viewed in PG(F,V). natCard and ncard are Lean’s natural cardinalities of types and sets, respectively, with value zero on infinite types and sets.

**Definition 1.3 (Has Disjoint Four Arcs).**

$$\forall F\in \operatorname{Fields}, \operatorname{HasDisjointFourArcs}\left(F\right) \Leftrightarrow (\exists A, B\subseteq PG\left(F, F^{3}\right), \operatorname{IsMaximalFourArc}\left(A\right) \land \operatorname{IsMaximalFourArc}\left(B\right) \land \operatorname{Disjoint}\left(A, B\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.HasDisjointFourArcs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here F³ is the space of triples over F. IsMaximalFourArc uses natural cardinalities and tests every rank-two subspace of this space.

**Definition 1.4 (Translation Certificate).**

$$\forall F\in \operatorname{CharTwoFields}, \forall H, K\in \operatorname{AddSubgroups}\left(F\right), \operatorname{TranslationCertificate}\left(H, K\right) \Leftrightarrow (\forall h\in H, \forall k\in K, h+k\neq 1 \land \operatorname{absTrace}\left(F, h/(1+h+k)^{2}\right)=0)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.TranslationCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every pair of subgroup values has a nonzero relative trace candidate and satisfies the indicated absolute-trace equation.

**Definition 1.5 (Projectivity Certificate).**

$$\forall F\in \operatorname{Fields}, \forall \delta\in F, \forall H\in \operatorname{AddSubgroups}\left(F\right), \operatorname{ProjectivityCertificate}\left(\delta, H\right) \Leftrightarrow (\forall x, y\in F, \operatorname{coordinateNorm}\left(\delta, x, y\right)\in H \Rightarrow y+1\neq 0 \Rightarrow \forall h\in H, \operatorname{coordinateNorm}\left(\delta, x+1, y\right)\neq h\cdot (y+1)^{2})$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.ProjectivityCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an affine point of the first arc whose image is affine, the second norm equation must fail for every subgroup element.

**Theorem 1.6 (Has Disjoint Four Arcs of translation).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall H, K\in \operatorname{AddSubgroups}\left(F\right), \operatorname{natCard}\left(H\right)=4 \Rightarrow (\operatorname{natCard}\left(K\right)=4 \Rightarrow (\operatorname{TranslationCertificate}\left(H, K\right) \Rightarrow \operatorname{HasDisjointFourArcs}\left(F\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_translation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjoin a root of a quadratic with trace-one constant and apply the translation certificate in its affine chart.

**Theorem 1.7 (Has Disjoint Four Arcs of projectivity).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall \delta\in F, \operatorname{absTrace}\left(F, \delta\right)=1 \Rightarrow (\forall H\in \operatorname{AddSubgroups}\left(F\right), \operatorname{natCard}\left(H\right)=4 \Rightarrow (\operatorname{ProjectivityCertificate}\left(\delta, H\right) \Rightarrow \operatorname{HasDisjointFourArcs}\left(F\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_projectivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the projectivity [x:y:z] ↦ [x+z:y:y+z]. Points that map to infinity cannot lie in the original arc.

**Theorem 1.8 (Of ring Equiv).**

$$\forall F, G\in \operatorname{Fields}, \operatorname{HasDisjointFourArcs}\left(F\right) \Rightarrow ((\exists r\in \operatorname{RingEquiv}\left(F, G\right), \operatorname{True}) \Rightarrow \operatorname{HasDisjointFourArcs}\left(G\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.of_ringEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each field isomorphism r from F to G, the coordinatewise map on triples gives a bijection of projective points and transports the line counts.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.HasDisjointFourArcs`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.IsMaximalFourArc`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.ProjectivityCertificate`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.TranslationCertificate`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.coordinateNorm`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_projectivity`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_translation`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.of_ringEquiv`
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence](NormIncidence.md)
