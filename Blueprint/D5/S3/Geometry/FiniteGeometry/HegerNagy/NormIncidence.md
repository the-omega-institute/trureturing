# Norm arcs and line incidence

## Abstract

A degree-two field norm constructs maximal arcs and reduces disjointness of translated arcs to a trace condition.

**Definition 1.1 (Line Points).**

$$\forall F, E\in \operatorname{Fields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \forall L\in \operatorname{Subspaces}\left(F, E\times F\right), \operatorname{linePoints}\left(L\right)=\{p\in PG\left(F, E\times F\right)\mid \operatorname{Subspace}\left(p\right)\subseteq L\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.linePoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

PG(F,V) is the set of one-dimensional subspaces of V over F. Subspace(p) is the one-dimensional subspace represented by p. Here V is E × F with its scalar action from the chosen F-algebra structure i.

**Definition 1.2 (Affine Point).**

$$\forall F, E\in \operatorname{Fields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \forall x\in E, \operatorname{affinePoint}\left(F, x\right)=[x, 1]\in PG\left(F, E\times F\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.affinePoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed the extension in the chart with last homogeneous coordinate one.

**Theorem 1.3 (Norm add scalar).**

$$\forall F, E\in \operatorname{FiniteFields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \operatorname{finrank}\left(F, E\right)=2 \Rightarrow (\forall u\in E, \forall t\in F, \operatorname{Norm}\left(F, E, u+\operatorname{algebraMap}\left(F, E, t\right)\right)=t^{2}+\operatorname{Trace}\left(F, E, u\right)\cdot t+\operatorname{Norm}\left(F, E, u\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.norm_add_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The algebra i fixes the scalar map, the norm and the relative trace. The identity uses rank two over the base field.

**Theorem 1.4 (Mem norm Conic iff).**

$$\forall F\in \operatorname{Fields}, \forall E\in \operatorname{FiniteFields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \operatorname{finrank}\left(F, E\right)=2 \Rightarrow (\forall a, s\in F, \forall x\in E, (x, s)\neq (0, 0) \Rightarrow ([x, s]\in \operatorname{normConic}\left(E, a\right) \Leftrightarrow \operatorname{Norm}\left(F, E, x\right)=a\cdot s^{2}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.mem_normConic_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The notation [x,s] denotes the ray of the nonzero vector (x,s) for the scalar action induced by i.

**Definition 1.5 (Projective Norm Arc).**

$$\forall F, E\in \operatorname{Fields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \forall c\in E, \forall H\in \operatorname{AddSubgroups}\left(F\right), \operatorname{projectiveNormArc}\left(c, H\right)=\{\operatorname{affinePoint}\left(F, c+x\right)\mid x\in E \land \operatorname{Norm}\left(F, E, x\right)\in H\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveNormArc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Translate the affine image of the norm preimage of the subgroup.

**Theorem 1.6 (Exists trace norm iff).**

$$\forall F, E\in \operatorname{FiniteCharTwoFields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \operatorname{finrank}\left(F, E\right)=2 \Rightarrow (\forall t, h\in F, (\exists x\in E, \operatorname{Trace}\left(F, E, x\right)=t \land \operatorname{Norm}\left(F, E, x\right)=h) \Leftrightarrow (t=0 \lor \operatorname{absTrace}\left(F, h/t^{2}\right)\neq 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.exists_trace_norm_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The norm and trace use the indicated quadratic algebra structure i. The right-hand quotient uses field division, with the zero-trace case included separately.

**Theorem 1.7 (Trace zero iff scalar).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall E\in \operatorname{FiniteFields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \operatorname{finrank}\left(F, E\right)=2 \Rightarrow (\forall x\in E, (\operatorname{Trace}\left(F, E, x\right)=0 \Leftrightarrow (\exists t\in F, x=\operatorname{algebraMap}\left(F, E, t\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.trace_zero_iff_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the specified algebra structure i, the trace-zero elements are the image of its scalar map.

**Theorem 1.8 (Card projective Norm Arc).**

$$\forall F, E\in \operatorname{FiniteFields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \operatorname{finrank}\left(F, E\right)=2 \Rightarrow (\forall c\in E, \forall H\in \operatorname{AddSubgroups}\left(F\right), \operatorname{natCard}\left(H\right)=4 \Rightarrow \operatorname{ncard}\left(\operatorname{projectiveNormArc}\left(c, H\right)\right)=3\cdot \operatorname{natCard}\left(F\right)+4)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.card_projectiveNormArc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

natCard is Lean’s natural cardinality of a type, and ncard is the corresponding cardinality of a set. The finite hypotheses make these ordinary finite cardinalities.

**Theorem 1.9 (Projective Line card inter).**

$$\forall F, E\in \operatorname{FiniteCharTwoFields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \operatorname{finrank}\left(F, E\right)=2 \Rightarrow (\forall c\in E, \forall H\in \operatorname{AddSubgroups}\left(F\right), \operatorname{natCard}\left(H\right)=4 \Rightarrow (\forall L\in \operatorname{Subspaces}\left(F, E\times F\right), \operatorname{finrank}\left(F, L\right)=2 \Rightarrow \operatorname{ncard}\left(\operatorname{inter}\left(\operatorname{projectiveNormArc}\left(c, H\right), \operatorname{linePoints}\left(L\right)\right)\right)\in \{0, 4\}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.projectiveLine_card_inter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Affine lines meet the norm levels in zero or four points in total. The line at infinity is external.

**Theorem 1.10 (Artin Schreier iff trace zero).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall c\in F, (\exists x\in F, x^{2}+x=c) \Leftrightarrow \operatorname{absTrace}\left(F, c\right)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.artinSchreier_iff_trace_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map x ↦ x²+x has kernel of order two. Its image is the kernel of the absolute trace.

**Theorem 1.11 (Disjoint projective Norm Arcs iff).**

$$\forall F, E\in \operatorname{FiniteCharTwoFields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \operatorname{finrank}\left(F, E\right)=2 \Rightarrow (\forall H, K\in \operatorname{AddSubgroups}\left(F\right), \operatorname{Disjoint}\left(\operatorname{projectiveNormArc}\left(0, H\right), \operatorname{projectiveNormArc}\left(1, K\right)\right) \Leftrightarrow (\forall h\in H, \forall k\in K, h+k\neq 1 \land \operatorname{absTrace}\left(F, h/(1+h+k)^{2}\right)=0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.disjoint_projectiveNormArcs_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A common point forces a relative trace determined by its two norms. The resulting trace-norm equation decides when an intersection exists.

**Definition 1.12 (Abs Trace).**

$$\forall F\in \operatorname{CharTwoFields}, \operatorname{absTrace}\left(F\right)\in \operatorname{LinearMaps}\left(GF\left(2\right), F, GF\left(2\right)\right) \land (\forall x\in F, \operatorname{absTrace}\left(F, x\right)=\operatorname{Trace}\left(GF\left(2\right), F, x\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/NormIncidence.absTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The absolute trace takes values in the prime field of order two.

**Definition 1.13 (Norm Conic).**

$$\forall F, E\in \operatorname{Fields}, \forall i\in \operatorname{FieldAlgebras}\left(F, E\right), \forall a\in F, \operatorname{normConic}\left(E, a\right)=\{\operatorname{affinePoint}\left(F, x\right)\mid x\in E \land \operatorname{Norm}\left(F, E, x\right)=a\}$$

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
