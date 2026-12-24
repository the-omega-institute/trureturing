# The Cayley isomorphism of a quadratic algebra

## Abstract

The Cayley map of a quadratic algebra identifies units modulo scalars with norm-one elements at nonzero discriminant. Its kernel and its range are determined over every field and at every discriminant.

Let K be any field and Q the quadratic algebra with basis 1, ω and ω² = a + bω. Write star for its conjugation, N for its norm and b² + 4a for its discriminant. Units of Q modulo nonzero scalars form the open part of the projective line over K where N does not vanish.

For K the rational numbers, a = -1 and b = 0, the norm q² + p² of q + pω vanishes only at zero. The quotient is then the whole rational projective line and the norm-one elements are the rational points of the unit circle. The last theorem of this page therefore contains the rational Cayley parametrization together with its group law, its inverse and the antipode.

For a separable quadratic field extension surjectivity is the quadratic case of Hilbert's Theorem 90. The page adds the split algebra and the exact behaviour at discriminant zero.

**Definition 1.1 (The normalized Cayley map).**

Lean statement: `D5/S3/Algebra/QuadraticCayleyTorus.cayley`

*Formalization.* `D5/S3/Algebra/QuadraticCayleyTorus.cayley` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A unit z is sent to z times the conjugate of its inverse, which is z divided by star z. The value lies in the unitary submonoid, whose elements are precisely those of norm one, and the map is a monoid homomorphism.

**Definition 1.2 (Scalar units).**

Lean statement: `D5/S3/Algebra/QuadraticCayleyTorus.scalars`

*Formalization.* `D5/S3/Algebra/QuadraticCayleyTorus.scalars` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the image of the nonzero elements of K inside the unit group of Q.

**Theorem 1.3 (The kernel in every case).**

Lean statement: `D5/S3/Algebra/QuadraticCayleyTorus.mem_ker_cayley_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticCayleyTorus.mem_ker_cayley_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all a and b in K, a unit lies in the kernel of the Cayley map if and only if it is a scalar, or both 2 = 0 in K and b = 0.

A unit lies in the kernel when it is fixed by conjugation. If y is its ω-coordinate, this says 2y = 0 and by = 0, so y vanishes unless 2 and b are both zero. In the exceptional case conjugation is the identity, so the condition holds for every unit and the kernel is the whole unit group.

**Theorem 1.4 (When the kernel consists of scalars).**

Lean statement: `D5/S3/Algebra/QuadraticCayleyTorus.cayley_ker_eq_scalars_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticCayleyTorus.cayley_ker_eq_scalars_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all a and b in K, the kernel of the Cayley map equals the scalar units if and only if it is not the case that both 2 = 0 in K and b = 0.

The description of the kernel in every case gives one direction. In the exceptional case the kernel is the whole unit group. It contains a unit x + ω, because x² - a cannot vanish at both x = 0 and x = 1.

**Theorem 1.5 (When every norm-one element is attained).**

Lean statement: `D5/S3/Algebra/QuadraticCayleyTorus.cayley_surjective_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticCayleyTorus.cayley_surjective_iff` (`✓ std3`). ∎

*Citation.* Keith Conrad (2026). *Linear independence of characters*. URL: <https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf>.

*Commentary.*

For all a and b in K, the Cayley map is surjective onto the norm-one elements if and only if b² + 4a is nonzero, or 2 = 0 in K and a is not a square in K. The characteristic is arbitrary and the algebra may split as K × K.

Suppose the discriminant is nonzero and w has norm one with w ≠ -1. If 1 + w had norm zero, the trace of w would be -2, and the identity relating trace, norm and discriminant would force the ω-coordinate of w to vanish and then w = -1. Hence 1 + w is a unit, and its Cayley image is w. The element -1 is the image of ω - star ω, whose square is the discriminant.

Suppose the discriminant is zero. Outside characteristic two, a unit mapping to -1 would have norm zero, so -1 is missed. In characteristic two the condition gives b = 0. If a = c², the element 1 + c + ω has norm one and differs from 1, while the Cayley map is constantly 1. If a is not a square, the only element of norm one is 1, and the map is surjective.

The two criteria together show that the kernel is scalar and the map is surjective exactly at nonzero discriminant. An imperfect field of characteristic two with b = 0 and a not a square has a surjective Cayley map at discriminant zero.

The cited source proves surjectivity for cyclic field extensions, which covers separable quadratic fields. The split algebra and the cases of discriminant zero are proved here directly.

**Theorem 1.6 (The range in every case).**

Lean statement: `D5/S3/Algebra/QuadraticCayleyTorus.mem_range_cayley_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticCayleyTorus.mem_range_cayley_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all a and b in K, a norm-one element w lies in the range of the Cayley map if and only if 1 + w is a unit, or w = -1 and moreover b² + 4a is nonzero or 2 = 0 in K.

If 1 + w is a unit, its Cayley image is w. For w = -1 the element ω - star ω works at nonzero discriminant, and in characteristic two -1 equals 1.

Conversely let w be the image of z. At nonzero discriminant either w = -1 or 1 + w is a unit. At discriminant zero in characteristic two the only value is 1 = -1. At discriminant zero otherwise, (1 + w) times star z is z + star z. Its norm is four times the norm of z, which is nonzero, so 1 + w is a unit.

**Theorem 1.7 (The isomorphism and its inverse).**

Lean statement: `D5/S3/Algebra/QuadraticCayleyTorus.cayley_quotient_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/QuadraticCayleyTorus.cayley_quotient_equiv` (`✓ std3`). ∎

*Citation.* Keith Conrad (2026). *Linear independence of characters*. URL: <https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf>.

*Commentary.*

Assume b² + 4a is nonzero. There is a group isomorphism from units modulo scalars onto norm-one elements with the following readings. The class of z goes to the Cayley image of z, which equals z² divided by N(z). For every norm-one w ≠ -1 the element 1 + w is a unit and its class is the preimage of w. The element ω - star ω is a unit and its class is the preimage of -1.

In rational circle coordinates write z = q + pω with ω² = -1. The formula z² / N(z) has coordinates (q² - p²)/(q² + p²) and 2pq/(q² + p²). The preimage of (x, y) other than (-1, 0) is the class of the pair with q = 1 + x and p = y, while (-1, 0) comes from the pair with q = 0.

## References

- Truth anchor: `D5/S3/Algebra/QuadraticCayleyTorus.cayley`
- Truth anchor: `D5/S3/Algebra/QuadraticCayleyTorus.cayley_ker_eq_scalars_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticCayleyTorus.cayley_quotient_equiv`
- Truth anchor: `D5/S3/Algebra/QuadraticCayleyTorus.cayley_surjective_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticCayleyTorus.mem_ker_cayley_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticCayleyTorus.mem_range_cayley_iff`
- Truth anchor: `D5/S3/Algebra/QuadraticCayleyTorus.scalars`
