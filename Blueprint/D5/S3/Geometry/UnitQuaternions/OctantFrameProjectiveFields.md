# Projective coefficient fields of the octant frame

## Abstract

The 64 octant boundary rotations have projective coefficient fields of degrees 1, 2 and 4. Their least common coefficient field has degree 64.

Let T be the ordered list of leaves after three integer edge-sum subdivisions of the positively oriented coordinate triangle. An ordered face (a,b,c) has children (a,u,w), (u,b,v), (w,v,c) and (u,v,w), where u=a+b, v=b+c and w=c+a. For t=(a,b,c), write A(t), B(t) and C(t) for the squared norms of a, b and c. The construction comes from the integer subdivision lab in Section 30.11. The public calculation is associated with Appendix G.8 of Omega Unification. https://github.com/the-omega-institute/trureturing-books/blob/6b00bf5edbd2b203630f1a3a782369e8b0c23cac/books/quantum-geometry/viz/octant-lmax-three-prime-gap-throat-sandbox/main.js#L195 https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7392356016 https://github.com/the-omega-institute/trureturing-requests/issues/1385

**Definition 1.1 (Directed Hamilton boundary).**

$$\forall t: Triangle, \operatorname{H}\left(t\right) = \operatorname{E}\left(\operatorname{c}\left(t\right), \operatorname{a}\left(t\right)\right) \cdot (\operatorname{E}\left(\operatorname{b}\left(t\right), \operatorname{c}\left(t\right)\right) \cdot \operatorname{E}\left(\operatorname{a}\left(t\right), \operatorname{b}\left(t\right)\right))$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.hamiltonBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write a(t), b(t) and c(t) for the ordered vertices. The real quaternion E(x,y) has scalar part the square root of the product of the squared norms plus x·y, and vector part x×y. The square root is the nonnegative real root. The factors act along AB, BC and CA in that order. Their scalar parts are positive on the frame. Positive division by the quaternion norm gives the unit lift of each short-edge rotation.

**Definition 1.2 (Radical field of a face).**

$$\forall t: Triangle, \operatorname{L}\left(t\right) = \mathbb{Q}(\sqrt{\operatorname{A}\left(t\right) \cdot \operatorname{B}\left(t\right)}, \sqrt{\operatorname{B}\left(t\right) \cdot \operatorname{C}\left(t\right)}, \sqrt{\operatorname{C}\left(t\right) \cdot \operatorname{A}\left(t\right)})$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.faceField` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adjoin the three real edge radicals to the rational image in the reals. All three radicals are positive on the frame.

**Definition 1.3 (The six-prime field).**

$$K = \mathbb{Q}(\sqrt{2}, \sqrt{3}, \sqrt{5}, \sqrt{7}, \sqrt{11}, \sqrt{13})$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.sixPrimeField` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The generators of K are the positive real roots of the six distinct primes.

**Theorem 1.4 (Least field of each face and the degree histogram).**

$$\begin{aligned}(\forall t \in T, \forall F: \operatorname{IntermediateField}\left(\mathbb{Q}, \mathbb{R}\right), \operatorname{L}\left(t\right) \le F \iff \operatorname{P}\left(F, \operatorname{H}\left(t\right)\right)) \land\\\operatorname{length}\left(T\right) = 64 \land [\operatorname{n}\left(1\right), \operatorname{n}\left(2\right), \operatorname{n}\left(4\right)] = [1, 21, 42]\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.projective_field_histogram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here F ranges over all real intermediate fields over the rationals, ordered by inclusion. P(F,q) means that q is nonzero and there exists a nonzero real scalar whose product with q has all four coordinates in the underlying real subfield of F. The count n(d) is the length of T filtered by rational vector-space dimension d of L(t).

Divide the boundary by twice the product of the norms of b and c. The resulting representative has vector part det(a,b,c) times a. This vector has a nonzero rational coordinate on each leaf. Dividing by that coordinate fixes the projective scaling and reduces field membership to membership of the scalar A√(BC)+(a·b)√(CA)+(b·c)A+(c·a)√(AB). The finite frame has nonzero determinants, positive norms and strictly positive edge dots. Subtracting the rational term (b·c)A leaves s=x+y+z, a sum of three positive terms with rational squares and rational product xyz. The identity 2(s+xyz/x²)x=s²+x²−y²−z² recovers x because the denominator is positive. The cyclic identities recover the other terms. Dividing by the nonzero rational coefficients recovers the three radicals even if their square classes coincide.

The three edge products define classes of nonzero rationals modulo squares. Their product is (ABC)². They span dimension zero when all are trivial, dimension one when some but not all are trivial, and dimension two when none is trivial. An integer square test suffices because a positive integer that is a rational square is an integer square. The corresponding field degrees are 1, 2 and 4.

**Theorem 1.5 (Least common field and its degree).**

$$\begin{aligned}(\forall F: \operatorname{IntermediateField}\left(\mathbb{Q}, \mathbb{R}\right), K \le F \iff (\forall t \in T, \operatorname{P}\left(F, \operatorname{H}\left(t\right)\right))) \land\\\operatorname{degree}\left(K\right) = 64\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.common_projective_field` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The field K is contained in F exactly when every boundary in the frame has projective coefficients over F. Thus K is the compositum of the face fields. The degree is the dimension over the rationals.

The edge norm pairs connect the unit squared norm to every other squared norm in the frame. At each step, dividing the edge radical by the known positive root gives the root of the other squared norm. The squared norms are 1, 2, 5, 6, 10, 13, 14, 18, 21 and 22. Their radicals generate K. Every nonempty subset product of the six distinct primes is squarefree and greater than one, so it is a nonsquare in the rationals. This is the square-class independence condition that makes each successive adjunction double the degree.

**Definition 1.6 (Universal rational projective coefficients).**

$$claim \iff \forall t \in T, \operatorname{P}\left(\perp, \operatorname{H}\left(t\right)\right)$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bottom intermediate field is the rational image in the reals. The claim requires a rational projective representative for every leaf. The rescaling in P may depend on the leaf.

**Theorem 1.7 (Universal rational representability fails).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If all 64 leaves permitted rational projective coordinates, their least fields would have total rational dimension 64. The actual profile instead gives 1 × 1 + 21 × 2 + 42 × 4 = 211. Therefore the universal rational representation fails. The first-corner example from the octant mesh gives a specific edge with radical √10.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.claim`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.common_projective_field`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.faceField`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.hamiltonBoundary`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.projective_field_histogram`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.result`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantFrameProjectiveFields.sixPrimeField`
- Dependency: [D5/S3/Factorization/Galois/IndependentSquareClassTower](../../Factorization/Galois/IndependentSquareClassTower.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame](OctantEdgeSumFrame.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/PositiveTriangleSpinField](PositiveTriangleSpinField.md)
