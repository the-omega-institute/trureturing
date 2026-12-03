# Norm arcs and line incidence

## Abstract

A degree-two field norm constructs maximal arcs and reduces disjointness of translated arcs to a trace condition.

**Definition 1.1 (Line Points).**

$$\forall L\in {\operatorname{Subspaces}} (F,E\times F),{\operatorname{linePoints}} (L)=\{p\in {\operatorname{PG}} (F,E\times F)\mid {\operatorname{subspace}} (p)\le L\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.linePoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Projective points on the line have representatives in the corresponding vector subspace.

**Definition 1.2 (Affine Point).**

$$\forall x\in E,{\operatorname{affinePoint}} (F,x)=[x,1]\in {\operatorname{PG}} (F,E\times F)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.affinePoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed the extension in the chart with last homogeneous coordinate one.

**Theorem 1.3 (Norm add scalar).**

$$\forall u\in E,\forall t\in F,{\operatorname{Norm}} (F,u+{\operatorname{embed}} (t))=t^{2}+{\operatorname{Trace}} (F,E,u)\cdot t+{\operatorname{Norm}} (F,u)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.norm_add_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the quadratic norm of a sum with a base-field scalar using the relative trace.

**Theorem 1.4 (Mem norm Conic iff).**

$$\forall a,s\in F,\forall x\in E,(x,s)\neq (0,0)\Rightarrow ([x,s]\in {\operatorname{normConic}} (E,a)\Leftrightarrow {\operatorname{Norm}} (F,x)=a\cdot s^{2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.mem_normConic_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership of a nonzero representative reduces to its quadratic equation.

**Definition 1.5 (Projective Norm Arc).**

$$\forall c\in E,\forall H\le F,{\operatorname{projectiveNormArc}} (c,H)=\{{\operatorname{affinePoint}} (F,c+x)\mid x\in E\land {\operatorname{Norm}} (F,x)\in H\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveNormArc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Translate the affine image of the norm preimage of the subgroup.

**Theorem 1.6 (Exists trace norm iff).**

$$\forall t,h\in F,(\exists x\in E,{\operatorname{Trace}} (F,E,x)=t\land {\operatorname{Norm}} (F,x)=h)\Leftrightarrow (t=0\lor {\operatorname{absTrace}} (F,h/t^{2})\neq 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.exists_trace_norm_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero relative trace, divide the quadratic equation by the square of its linear coefficient and apply the absolute-trace criterion.

**Theorem 1.7 (Trace zero iff scalar).**

$$\forall x\in E,{\operatorname{Trace}} (F,E,x)=0\Leftrightarrow x\in {\operatorname{range}} ({\operatorname{embed}} )$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.trace_zero_iff_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fixed field of the relative Frobenius is the base field.

**Theorem 1.8 (Card projective Norm Arc).**

$$\forall c\in E,\forall H\le F,{\operatorname{card}} (H)=4\Rightarrow {\operatorname{card}} ({\operatorname{projectiveNormArc}} (c,H))=3\cdot {\operatorname{card}} (F)+4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.card_projectiveNormArc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero norm contributes one point and the other three norms each contribute q+1.

**Theorem 1.9 (Projective Line card inter).**

$$\forall c\in E,\forall H\le F,\forall L\in {\operatorname{Subspaces}} (F,E\times F),{\operatorname{card}} (H)=4\land {\operatorname{dim}} (L)=2\Rightarrow {\operatorname{card}} ({\operatorname{inter}} ({\operatorname{projectiveNormArc}} (c,H),{\operatorname{linePoints}} (L)))\in \{0,4\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveLine_card_inter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Affine lines meet the norm levels in zero or four points in total. The line at infinity is external.

**Theorem 1.10 (Artin Schreier iff trace zero).**

$$\forall c\in F,(\exists x\in F,x^{2}+x=c)\Leftrightarrow {\operatorname{absTrace}} (F,c)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.artinSchreier_iff_trace_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map x ↦ x²+x has kernel of order two. Its image is the kernel of the absolute trace.

**Theorem 1.11 (Disjoint projective Norm Arcs iff).**

$$\forall H,K\le F,{\operatorname{Disjoint}} ({\operatorname{projectiveNormArc}} (0,H),{\operatorname{projectiveNormArc}} (1,K))\Leftrightarrow (\forall h\in H,\forall k\in K,h+k\neq 1\land {\operatorname{absTrace}} (F,h/(1+h+k)^{2})=0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.disjoint_projectiveNormArcs_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common point forces a relative trace determined by its two norms. The resulting trace-norm equation decides when an intersection exists.

**Definition 1.12 (Abs Trace).**

$$\forall x\in F,{\operatorname{absTrace}} (F,x)={\operatorname{Trace}} ({\operatorname{GF}} (2),F,x)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.absTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The absolute trace takes values in the prime field of order two.

**Definition 1.13 (Norm Conic).**

$$\forall a\in F,{\operatorname{normConic}} (E,a)=\{{\operatorname{affinePoint}} (F,x)\mid x\in E\land {\operatorname{Norm}} (F,x)=a\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.normConic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A norm level homogenizes by the square of the last coordinate.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.absTrace`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.affinePoint`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.artinSchreier_iff_trace_zero`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.card_projectiveNormArc`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.disjoint_projectiveNormArcs_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.exists_trace_norm_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.linePoints`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.mem_normConic_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.normConic`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.norm_add_scalar`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveLine_card_inter`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveNormArc`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.trace_zero_iff_scalar`
