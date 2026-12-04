# A square-root error scale for reconstructing a quaternion orbit

## Abstract

How far apart can equal-norm quaternions be when all five coaxial readings nearly agree?

Fix the y and z axes and the three pairwise coordinate bisectors. Let B(p,n) be the normalized projection of the quaternion-conjugated direction back onto its prepared line. Put N equal to the common squared norm of p and q. The squared orbit distance takes the minimum squared Euclidean distance from p to q, −q, q* and −q*. The four choices account for the two independent signs of the scalar and imaginary parts.

**Theorem 1.1 (Global upper bound and unit-norm lower examples).**

$$0 \le e \implies S(e, B)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/CoaxialOrbitStability.coaxial_orbit_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The law S uses an absolute error allowance e in each of the five scalar readings. If the readout differences do not exceed e, the squared orbit distance is at most ((3+√18)29/6)Ne. Conversely, for each e between zero and two there is a unit signal whose readings differ from the scalar identity by at most e and whose squared orbit distance from the identity is at least e/2. Taking ordinary distances gives the sharp global exponent one half.

Let H be the difference of the two imaginary-vector outer products. The readout differences give five bounded linear defects of H, with one factor of the squared line length. In the exact design the common kernel is spanned by a nonsingular matrix T. The noisy equations bound all the entries of H−sT for a suitable scalar s. Because H has a kernel vector, invertibility of T bounds s and hence all six coefficients of H. Equal total norm then controls the squared scalar discrepancy. The imaginary discrepancy uses the inner product of the two imaginary vectors to choose their relative sign.

For the lower family take the identity and the unit quaternion with first imaginary coordinate t and scalar component √(1−t²), where t²=e/2. Both directions of the imaginary sign have squared distance at least t² from the identity. The normalized readings change by at most 2t². Thus small deviations close to a scalar signal realize the square-root scale. The upper coefficient (3+√18)29/6 bounds every pair of same-norm signals measured along these five fixed lines.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/CoaxialOrbitStability.coaxial_orbit_stability`
- Dependency: [D5/S3/Geometry/UnitQuaternions/SharpCoaxialAxisCount](SharpCoaxialAxisCount.md)
