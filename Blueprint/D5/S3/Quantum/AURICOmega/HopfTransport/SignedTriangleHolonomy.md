# The signed quaternion rotor of a spherical triangle

## Abstract

The ordered two-reflection transport around a unit three-sphere triangle has an explicit rotor.

**Definition 1.1 (Oriented cross product).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.imagCross`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.imagCross` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the cross product of the imaginary coordinates in the order i, j, k.

**Definition 1.2 (Quaternion Gram inner product).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.gramDot`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.gramDot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the four products of the corresponding real coordinates.

**Definition 1.3 (Transport along one short edge).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.edge`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.edge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For unit endpoints a and b with b different from −a, compose the point reflection at a with the point reflection at their geodesic midpoint. The expression acts on any ambient quaternion q.

**Definition 1.4 (Ordered triangular loop).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.holonomy`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.holonomy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compose the edge transports in traversal order a to b to c to a.

**Theorem 1.5 (The full loop, its transverse rotation, and the half-angle law).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.signed_transport_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.signed_transport_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a, b and c be unit quaternions with non-antipodal consecutive vertices. Write x = ⟨a,b⟩, y = ⟨b,c⟩ and z = ⟨a,c⟩, put D = 1+x+y+z, and let Δ be their Gram determinant. The vector v is the cross product of the imaginary parts of a⁻¹b and a⁻¹c. Its squared norm is Δ. The squared rotor norm N = D²+Δ = 2(1+x)(1+y)(1+z) is positive. In coordinates based at a, the loop acts by conjugation with (D+v)/√N. On the imaginary plane orthogonal to v the cosine coefficient is (D²−Δ)/N and the coefficient of the cross product by v is 2D/N. The reversed loop undoes the whole ambient map. At D = 0 the loop negates that plane, and at Δ = 0 it is the ambient identity. For D different from zero and any E with cosine (D²−Δ)/N, tan²(E/2) equals Δ/D².

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.edge`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.gramDot`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.holonomy`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.imagCross`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/SignedTriangleHolonomy.signed_transport_spec`
