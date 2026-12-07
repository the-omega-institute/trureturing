# Orthocentric simplex lifts for nonminimal s-tight measurements

## Abstract

Weighted orthocentric simplex lifts of nonminimal strictly s-tight measurements.

Let H be a finite-dimensional real inner product space with its given Euclidean structure. Fix the label set I = Fin(n), the state body S, and families of vectors ψ in H and weights c in the reals indexed by I.

**Definition 1.1 (The dual state body).**

$$y\in\operatorname{DualStateBody}\left(S\right)\iff\forall x\in S,-1\leq\langle y,x\rangle$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.DualStateBody` (`✓ std3`).

*Citation.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

The lower bound follows the sign convention in Proposition 2.

**Definition 1.2 (A measurement on the fixed state body).**

$$\operatorname{Measurement}\left(S, \psi, c\right)\iff(\operatorname{compact}\left(S\right)) \land (\operatorname{convex}\left(S\right)) \land (0\in\operatorname{int}\left(S\right)) \land (\forall i\in I,\psi_{i}\in\operatorname{DualStateBody}\left(S\right)) \land (\forall i\in I,0<c_{i}) \land (\sum_{i\in I}c_{i} = 1) \land (\sum_{i\in I}c_{i}\psi_{i} = 0)$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.Measurement` (`✓ std3`).

*Citation.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

The body is compact and convex and contains zero in its interior. Proposition 2 encodes each outcome by its dual-body vector and positive weight. Normalization and weighted closure preserve the whole measurement.

**Definition 1.3 (Strict scalability).**

$$\operatorname{StrictSTight}\left(\psi\right)\iff\exists s,A,(\forall i\in I,0<s_{i}) \land (0<A) \land (\forall x\in H,\sum_{i\in I}s_{i}^{2}\langle x,\psi_{i}\rangle\psi_{i} = Ax)$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.StrictSTight` (`✓ std3`).

*Citation.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

Definitions 3 and 6 require strictly positive scaling factors for all labels and a strictly positive tight-frame bound.

**Definition 1.4 (Positive barycentric coordinates of zero).**

$$\operatorname{PositiveBarycentric}\left(R, p\right)\iff(\forall i\in I,0<p_{i}) \land (\sum_{i\in I}p_{i} = 1) \land (\sum_{i\in I}p_{i}R_{i} = 0)$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.PositiveBarycentric` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

The positive coefficients sum to one and their affine combination is zero.

**Definition 1.5 (The signed Gram matrix).**

$$\operatorname{SignedGram}\left(R, p\right)\iff\exists \sigma,(0<\sigma) \land (\forall i\in I,\forall j\in I,\langle R_{i},R_{j}\rangle = \sigma(\frac{\delta_{ij}}{p_{i}} - 1))$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.SignedGram` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

The off-diagonal entries are the common negative number −σ. The diagonal entry at label i is σ(1/pᵢ−1).

**Definition 1.6 (Altitudes through zero).**

$$\operatorname{AltitudesAtZero}\left(R\right)\iff\forall i\in I,R_{i}\in\operatorname{vectorSpan}\left(\operatorname{oppositeVertices}\left(R, i\right)\right)^{\perp}$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.AltitudesAtZero` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

The direction from zero to each vertex is orthogonal to the direction space of the opposite face.

**Definition 1.7 (Acute edge angles).**

$$\operatorname{AcuteAngles}\left(R\right)\iff\forall i,j,k\in I,(i \ne j) \land (i \ne k) \land (j \ne k)\to 0<\operatorname{angle}\left(R_{i} - R_{k}, R_{j} - R_{k}\right)<\frac{\pi}{2}$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.AcuteAngles` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

At every vertex k the two edges to distinct other vertices make an angle strictly between zero and π/2.

**Definition 1.8 (The coisometry identity).**

$$\operatorname{Coisometry}\left(Q\right)\iff\forall x\in H,Q\left(Q^{*}\left(x\right)\right) = x$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.Coisometry` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

The displayed equality holds for every x in H. Equivalently QQ* is the identity.

**Definition 1.9 (The labelled simplex and its orthogonal projection).**

$$\exists E,R,p,Q,(\operatorname{dim}\left(E\right) = \operatorname{card}\left(I\right) - 1) \land (\operatorname{AffineIndependent}\left(R\right)) \land (\operatorname{PositiveBarycentric}\left(R, p\right)) \land (0\in\operatorname{int}\left(\operatorname{conv}\left(\operatorname{range}\left(R\right)\right)\right)) \land (\operatorname{SignedGram}\left(R, p\right)) \land (\operatorname{AltitudesAtZero}\left(R\right)) \land (\operatorname{AcuteAngles}\left(R\right)) \land (\operatorname{Coisometry}\left(Q\right)) \land (\operatorname{Isometry}\left(Q^{*}\right)) \land (Q^{*}Q = \operatorname{proj}\left(\operatorname{range}\left(Q^{*}\right)\right)) \land (\forall i\in I,Q\left(R_{i}\right) = \frac{c_{i}}{p_{i}}\psi_{i})$$

*Formalization.* `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.SimplexLift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Commentary.*

The space E is a finite-dimensional real inner product space. Its labelled vertices are affinely independent and span the full simplex in dimension n−1. Zero is its interior orthocentre. The adjoint Q* identifies H isometrically with its range in E. Under this identification Q is orthogonal projection, with the image specified separately for every label.

**Theorem 1.10 (Strictly s-tight IC measurements are precisely the weighted simplex lifts).**

$$((\operatorname{Measurement}\left(S, \psi, c\right)) \land (\operatorname{span}\left(\operatorname{range}\left(\psi\right)\right) = H) \land (\operatorname{dim}\left(H\right) + 1<n))\to(\operatorname{StrictSTight}\left(\psi\right)\iff\operatorname{Nonempty}\left(\operatorname{SimplexLift}\left(\psi, c\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.nonminimal_strictSTightIC_iff_simplexLift` (`✓ std3`). ∎

*Resolves.* `Problems/bereza-2026-nonminimal-stight-ic` (proved) by `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.nonminimal_strictSTightIC_iff_simplexLift`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bereza-2026-nonminimal-stight-ic","declaration_gid":"D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.nonminimal_strictSTightIC_iff_simplexLift","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Piotr Bereza, Wojciech Słomczyński, Anna Szymusiak (2026). *From minimal informationally complete measurements to orthocentric simplices and back again*. DOI: [10.48550/arXiv.2608.00809](https://doi.org/10.48550/arXiv.2608.00809). URL: <https://arxiv.org/abs/2608.00809v1>.

*Acknowledgement.* Sigrid B. Heineken, Patricia M. Morillas, Pablo Tarazaga (2020). *Balanced frames: a useful tool in signal processing with good properties*. DOI: [10.48550/arXiv.1904.00920](https://doi.org/10.48550/arXiv.1904.00920). URL: <https://arxiv.org/abs/1904.00920v3>.

*Commentary.*

The question in §8.4(i) concerns n > dim H + 1. The equivalence keeps the state body, Euclidean structure and all cᵢ fixed. Spanning expresses informational completeness. Coincident and zero outcomes retain their labels.

Normalize synthesis by sending eᵢ to sᵢψᵢ/√A. The tight frame equation makes this map T a coisometry. Normalize (cᵢ/sᵢ) to a positive unit vector u. Weighted closure gives Tu = 0, so T* lands in u⊥. Use pᵢ = uᵢ² and scale all eᵢ/uᵢ−u by √A times the norm of (cᵢ/sᵢ). Coordinate evaluation proves affine independence and weighted closure, and the Gram computation gives the signed matrix. The restriction of T gives the labelled images.

For the converse, the altitude condition gives constant off-diagonal Gram entries as in Theorem 7(b). Positive barycentric closure gives their negative sign and determines the diagonal entries. The covariance Σᵢ pᵢRᵢRᵢ* takes each vertex Rⱼ to σRⱼ, so it is σI on their span E. Transport through Q and Q* yields the strict scalings cᵢ/√pᵢ.

Theorem 4.10 of Heineken, Morillas and Tarazaga gives the regular simplex projection for balanced Parseval frames. Here the closure vector can be nonconstant, yielding the positive weighted orthocentric simplex and the exact prescribed measurement images.

## References

- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.AcuteAngles`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.AltitudesAtZero`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.Coisometry`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.DualStateBody`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.Measurement`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.PositiveBarycentric`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.SignedGram`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.SimplexLift`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.StrictSTight`
- Truth anchor: `D5/S3/Analytic/Convexity/BerezaMeasurementSimplexLift.nonminimal_strictSTightIC_iff_simplexLift`
