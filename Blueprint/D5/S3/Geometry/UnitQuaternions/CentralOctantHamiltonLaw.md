# The central octant Hamilton product

## Abstract

The repeated central child of the coordinate octant has exact integer Gram, determinant and Hamilton product formulas at every depth.

Begin with the ordered coordinate unit vectors in three dimensions. Replace an ordered triangle (a,b,c) by its central child (a+b,b+c,c+a) using integer sums without dividing the coordinates. Section 30.11 of Omega Unification contains the subdivision lab. The research note for Appendix G.8 gives the all-depth phase calculation and its depth-three value. https://github.com/the-omega-institute/trureturing-books/blob/6b00bf5edbd2b203630f1a3a782369e8b0c23cac/books/quantum-geometry/viz/octant-lmax-three-prime-gap-throat-sandbox/main.js#L195 https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7392356016

**Theorem 1.1 (The integer column update).**

$$\forall t: Triangle, \operatorname{V}\left(\operatorname{centralChild}\left(t\right)\right) = \operatorname{V}\left(t\right) \cdot C$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.columns_centralChild` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equality holds for every ordered triangle of natural-coordinate vertices. V puts the three vertex vectors in columns of a three-by-three integer matrix. The matrix C is I+P, where P sends the first coordinate vector to the second, the second to the third and the third to the first.

**Theorem 1.2 (The columns at depth n).**

$$\forall n \in \mathbb{N}, \operatorname{V}\left(t_{n}\right) = C^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.columns_centralTriangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The triangle t at depth zero is the ordered coordinate octant. At each successor depth take its central child. Its column matrix starts at the identity and is multiplied on the right by C at each step.

**Theorem 1.3 (The common Gram offset).**

$$\forall n \in \mathbb{N}, 0 \le h_{n} \land 1 + 3 \cdot h_{n} = 4^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.offset_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer offset h starts at zero and obeys the recurrence h at the next depth equals 4h+1.

**Theorem 1.4 (The Gram matrix).**

$$\forall n \in \mathbb{N}, (C^{n})^{T} \cdot C^{n} = I + h_{n} \cdot J$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.centralMatrix_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

J is the three-by-three all-ones matrix. The three squared vertex norms are s=1+h and the three pairwise dot products are h. The Gram step follows from C transpose times (I+hJ) times C equaling I+(4h+1)J.

**Theorem 1.5 (The oriented determinant).**

$$\forall n \in \mathbb{N}, \operatorname{det}\left(C^{n}\right) = 2^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.centralMatrix_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant of C is two. Multiplicativity gives the positive determinant 2 to the power n, so the three canonical integer columns are linearly independent at every depth.

**Theorem 1.6 (Squared norms and pairwise dots).**

$$\begin{aligned}\forall n \in \mathbb{N}, \Vert a_{n}\Vert^{2}=\Vert b_{n}\Vert^{2}=\Vert c_{n}\Vert^{2}=1 + h_{n} \land\\a_{n} \cdot b_{n}=b_{n} \cdot c_{n}=c_{n} \cdot a_{n}=h_{n}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.centralTriangle_dots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here a, b and c are the ordered vertices of the canonical triangle at depth n. These are equalities of integers obtained from the three diagonal and three off-diagonal entries of its column Gram matrix.

**Theorem 1.7 (The integral Hamilton product and its scale).**

$$\forall n \in \mathbb{N}, Q_{n} = 2 \cdot s \cdot (s \cdot (1 + 4 \cdot h_{n}), 2^{n} \cdot a_{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.integerBoundary_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write a, b and c for the ordered vertices at the chosen depth, with a the initial vertex. On the edge from x to y the quaternion has scalar part s+x·y and imaginary vector x×y. The product Q is the CA factor times the product of the BC factor and the AB factor. Thus the AB factor acts first, on the right.

Each edge-norm product is s², with positive square root s because s=1+h is positive. All three pair square classes are therefore trivial, with no independence or strict edge-dot hypothesis. At depth zero the edge dots vanish. Substituting s, h and the oriented determinant into the directed triangle identity gives the displayed scalar and imaginary coordinates of the exact integer product.

Dividing by the positive common factor 2s leaves a rational projective representative. A unit quaternion would require division by its Euclidean quaternion norm. At depth three, h=21 and s=22, the initial vertex is (2,3,3), and the canonical central boundary is 44 times (1870,16,24,24), or 88 times the primitive tuple (935,8,12,12).

**Theorem 1.8 (The projective phase square).**

$$\forall n \in \mathbb{N}, \operatorname{Re}\left(Q_{n}\right) > 0 \land \operatorname{phaseSq}\left(Q_{n}\right) = \frac{4^{n}}{(1 + h_{n}) \cdot (1 + 4 \cdot h_{n})^{2}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.phaseSq_integerBoundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The phase square is the sum of the squares of the three imaginary coordinates divided in the rationals by the square of the scalar coordinate. Its scalar is positive at every depth. The common factor 2s cancels, and the squared imaginary length of the remaining representative is 4 to the power n times s.

This ratio is the squared tangent of the quaternion phase. It equals one at the coordinate root and 32/79475 at depth three.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.centralMatrix_det`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.centralMatrix_gram`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.centralTriangle_dots`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.columns_centralChild`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.columns_centralTriangle`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.integerBoundary_eq`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.offset_spec`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw.phaseSq_integerBoundary`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame](OctantEdgeSumFrame.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/PositiveTriangleSpinField](PositiveTriangleSpinField.md)
