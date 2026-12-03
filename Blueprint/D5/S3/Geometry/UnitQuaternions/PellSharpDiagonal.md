# Sharp diagonal readings from Pell half-turns

## Abstract

Rational quaternion half-turns attain the exact signed diagonal reading −1/H² at arbitrarily large least heights H.

**Definition 1.1 (Signed diagonal reading).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.diagonalReading`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.diagonalReading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write F(q) for diagonalReading(q). In the rational Hamilton quaternions the vector v = (1,1,1) is represented by i+j+k. Form the Hamilton product q(i+j+k)q̄, where q̄ negates the three imaginary coordinates. The dot product with v is the sum of the i, j and k coordinates of that product. For unit q, q̄ is the inverse of q, so this is the signed dot product of v with its rotated image.

**Definition 1.2 (Pure quaternion with a supplied denominator).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.pureRotor`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.pureRotor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For integers H, x, y and z, pureRotor(H,x,y,z) has real coordinate zero and imaginary coordinates x/H, y/H and z/H. Lean's rational division gives zero in these coordinates when H = 0. The quantity normSq(q) is the sum of the squares of its four coordinates.

**Definition 1.3 (Integers that clear the coordinates).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.Clears`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.Clears` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Clears(k,q) means that multiplying each of the four rational coordinates of q by the integer k gives an integer. The least positive such k is the height of q.

**Theorem 1.4 (Arbitrarily large least heights attain H²F = −1).**

$$\forall N \in \mathbb{N},\; \exists H \in \mathbb{Z}, x \in \mathbb{Z}, y \in \mathbb{Z}, z \in \mathbb{Z},\; N < H \land \left(2 \cdot \left(x + y + z\right)^{2} - 3 \cdot H^{2} = -1 \land \left(\operatorname{normSq}\left(\operatorname{pureRotor}\left(H, x, y, z\right)\right) = 1 \land \left(H^{2} \cdot \operatorname{F}\left(\operatorname{pureRotor}\left(H, x, y, z\right)\right) = -1 \land \left(\operatorname{Clears}\left(H, \operatorname{pureRotor}\left(H, x, y, z\right)\right) \land \left(\forall k \in \mathbb{Z},\; \operatorname{Clears}\left(k, \operatorname{pureRotor}\left(H, x, y, z\right)\right) \Rightarrow H \mid k\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.unbounded_pell_rotors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set S = x+y+z and q = pureRotor(H,x,y,z). The bound N is natural and is included in the integers for the comparison N < H. The product H²F(q) is taken in the rationals.

Start with (z,h) = (0,0) and put S = 3z+1 and H = 2h+1. One step replaces (z,h) by (49z+40h+36, 60z+49h+44), or equivalently (S,H) by (49S+60H, 40S+49H). On 2S+H√6 this is multiplication by the norm-one unit 49+20√6 = (5+2√6)². Thus the orbit is (2+√6)(5+2√6)²ⁿ for n ≥ 0, preserving the norm −2 and hence 2S²−3H² = −1. The step keeps z nonnegative and increases h by at least one. After N steps h ≥ N, so H = 2h+1 > N.

Take x = z+h+1 and y = z−h. Their sum with z is S, and 6(x²+y²+z²−H²) = 2S²−3H²+1 = 0. Hence the axis vector u = (x,y,z)/H has unit length. Hamilton conjugation by its pure unit quaternion sends v to 2(u·v)u−v, the half-turn about u. Dotting with v gives F(q) = 2(S/H)²−3, so H²F(q) = 2S²−3H² = −1.

Multiplication by H gives the integral coordinates (0,x,y,z). If k also clears q, write its three scaled imaginary coordinates as b, c and d. Then kS = H(b+c+d), and the Pell identity yields k = H(3kH−2S(b+c+d)). Thus H divides every clearing integer and is the least positive one.

For any rational unit quaternion cleared by a positive integer H, the Hamilton product of Hq, i+j+k and the conjugate of Hq has integer coordinates. Thus H²F(q) is an integer and every nonzero reading has magnitude at least 1/H². These half-turns attain that magnitude with F(q) = −1/H² at their least positive heights.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.Clears`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.diagonalReading`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.pureRotor`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PellSharpDiagonal.unbounded_pell_rotors`
