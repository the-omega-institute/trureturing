# Projective construction of disjoint arcs

## Abstract

Translation and projectivity give two constructions of disjoint maximal arcs in the projective plane over a finite field.

**Definition 1.1 (Coordinate Norm).**

$$\forall \delta ,x,y\in F,{\operatorname{coordinateNorm}} (\delta ,x,y)=x^{2}+x\cdot y+\delta \cdot y^{2}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.coordinateNorm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The element represented by (x,y) in a quadratic basis with relative trace one and norm δ has this norm.

**Definition 1.2 (Is Maximal Four Arc).**

$$\forall S\subseteq {\operatorname{PG}} (F,V),{\operatorname{IsMaximalFourArc}} (S)\Leftrightarrow ({\operatorname{card}} (S)=3\cdot {\operatorname{card}} (F)+4\land \forall L\in {\operatorname{Subspaces}} (F,V),{\operatorname{dim}} (L)=2\Rightarrow {\operatorname{card}} ({\operatorname{inter}} (S,{\operatorname{PG}} (F,L)))\in \{0,4\})$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.IsMaximalFourArc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The size is 3q+4. The incidence clause ranges over every two-dimensional vector subspace, whose projectivization is a line.

**Definition 1.3 (Has Disjoint Four Arcs).**

$${\operatorname{HasDisjointFourArcs}} (F)\Leftrightarrow (\exists A,B\subseteq {\operatorname{PG}} (2,F),{\operatorname{IsMaximalFourArc}} (A)\land {\operatorname{IsMaximalFourArc}} (B)\land {\operatorname{Disjoint}} (A,B))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.HasDisjointFourArcs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The plane is the space of rays of triples over the field. Each of the two sets satisfies the maximal-arc predicate.

**Definition 1.4 (Translation Certificate).**

$$\forall H,K\le F,{\operatorname{TranslationCertificate}} (H,K)\Leftrightarrow (\forall h\in H,\forall k\in K,h+k\neq 1\land {\operatorname{absTrace}} (F,h/(1+h+k)^{2})=0)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.TranslationCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every pair of subgroup values has a nonzero relative trace candidate and satisfies the indicated absolute-trace equation.

**Definition 1.5 (Projectivity Certificate).**

$$\forall \delta \in F,\forall H\le F,{\operatorname{ProjectivityCertificate}} (\delta ,H)\Leftrightarrow (\forall x,y\in F,{\operatorname{coordinateNorm}} (\delta ,x,y)\in H\Rightarrow y+1\neq 0\Rightarrow \forall h\in H,{\operatorname{coordinateNorm}} (\delta ,x+1,y)\neq h\cdot (y+1)^{2})$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.ProjectivityCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For an affine point of the first arc whose image is affine, the second norm equation must fail for every subgroup element.

**Theorem 1.6 (Has Disjoint Four Arcs of translation).**

$$\forall H,K\le F,{\operatorname{card}} (H)=4\land {\operatorname{card}} (K)=4\land {\operatorname{TranslationCertificate}} (H,K)\Rightarrow {\operatorname{HasDisjointFourArcs}} (F)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_translation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjoin a root of a quadratic with trace-one constant and apply the translation certificate in its affine chart.

**Theorem 1.7 (Has Disjoint Four Arcs of projectivity).**

$$\forall \delta \in F,\forall H\le F,{\operatorname{absTrace}} (F,\delta )=1\land {\operatorname{card}} (H)=4\land {\operatorname{ProjectivityCertificate}} (\delta ,H)\Rightarrow {\operatorname{HasDisjointFourArcs}} (F)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.hasDisjointFourArcs_of_projectivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the projectivity [x:y:z] ↦ [x+z:y:y+z]. Points that map to infinity cannot lie in the original arc.

**Theorem 1.8 (Of ring Equiv).**

$$(\exists r\in {\operatorname{RingEquiv}} (F,G),{\operatorname{HasDisjointFourArcs}} (F))\Rightarrow {\operatorname{HasDisjointFourArcs}} (G)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/ProjectiveConstruction.of_ringEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transport homogeneous coordinates componentwise. The induced semilinear equivalence preserves line dimension, point count and disjointness.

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
