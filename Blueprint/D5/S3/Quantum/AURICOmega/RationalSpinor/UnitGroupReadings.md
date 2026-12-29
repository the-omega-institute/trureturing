# Readings on groups of unit rational quaternions

## Abstract

The bi-invariant kernel on groups of unit rational quaternions, and the overlaps and reading differences that two of their points can have.

a, b, t and d are rational numbers, given as fractions and compared by value. U(a, b) consists of the quaternions of norm one with rational coordinates and with i ^ 2 = -a, j ^ 2 = -b and i j = -j i. In the norm and in the inner product the four coordinates have the weights 1, a, b and a b. The operation is multiplication, and e is the unit. The kernel is K(x, y) = (1 + inner(x, y)) / 2.

biinvariant(K) means that K is symmetric, has values between 0 and 1, has the value 1 exactly at equal points, is positive semidefinite, and does not change when both points are multiplied by the same element on the left or on the right. Its quadratic forms are nonnegative over every commutative ring in the lowest universe with a compatible notion of nonnegative element and a map from the ratios; this is the meaning of positive semidefinite here.

**Theorem 1.1 (The kernel on the group of unit quaternions).**

$${(\forall a, b, \left(0 < a \land 0 < b\right) \Rightarrow \left(\left(\left(\operatorname{group}\left(\operatorname{U}\left(a, b\right)\right) \land \operatorname{biinvariant}\left(K\right)\right) \land {(\exists u, w, u \cdot w \ne w \cdot u)}\right) \land {(\exists p, \operatorname{K}\left(e, p\right) = 0)}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.kernel_on_unit_group` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The points u, w and p lie in U(a, b). The kernel vanishes at the unit and its negative.

This is Omega.UnitQuat.group_laws, Omega.RationalQuat.kernel_separated, Omega.RationalQuat.turns_not_commuting and Omega.RationalQuat.kernel_neg_one.

**Theorem 1.2 (The kernel as a quarter of a norm).**

$${(\forall a, b, x, y, \operatorname{quarter}\left(\operatorname{norm}\left(x + y\right)\right) = \operatorname{K}\left(x, y\right) \land \operatorname{quarter}\left(\operatorname{norm}\left(x - y\right)\right) = 1 - \operatorname{K}\left(x, y\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.kernel_is_quarter_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

x and y are unit quaternions for the weights a and b, which may be any rational numbers. quarter(u) is one quarter of u.

This is Omega.RationalQuat.kernel_eq_norm_add and Omega.RationalQuat.one_sub_kernel_eq_norm_sub.

**Theorem 1.3 (A group with prescribed overlap and reading difference).**

$${(\forall t, d, \left(0 \le t \land d \cdot d \le 1 - t\right) \Rightarrow {(\exists a, b, \left(\left(\left(\left(\left(0 < a \land 0 < b\right) \land \operatorname{group}\left(\operatorname{U}\left(a, b\right)\right)\right) \land \operatorname{biinvariant}\left(K\right)\right) \land {(\exists p, \operatorname{K}\left(e, p\right) = 0)}\right) \land {(\exists u, w, u \cdot w \ne w \cdot u)}\right) \land {(\exists y, z, \left(\operatorname{K}\left(e, y\right) = t \land \operatorname{K}\left(e, z\right) = \operatorname{half}\left(1 + d\right)\right) \land \operatorname{K}\left(y, z\right) = \operatorname{half}\left(1 - d\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.group_with_prescribed_readings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The points p, u, w, y and z lie in U(a, b). The two readings K(e, z) and K(y, z) have the sum 1 and the difference d. half(u) is one half of u.

This is Omega.RationalQuat.exists_rational_group_kernel_with_readings.

**Theorem 1.4 (The attainable pairs of overlap and reading difference).**

$${(\forall t, d, {(\exists a, b, y, z, \left(\left(\left(0 < a \land 0 < b\right) \land \operatorname{K}\left(e, y\right) = t\right) \land \operatorname{K}\left(e, z\right) = \operatorname{half}\left(1 + d\right)\right) \land \operatorname{K}\left(y, z\right) = \operatorname{half}\left(1 - d\right))} \Leftrightarrow \left(0 \le t \land d \cdot d \le 1 - t\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.readings_exist_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

y and z lie in U(a, b). The equivalence concerns these groups and this kernel. It does not say which readings other groups or other kernels can have.

This is Omega.RationalQuat.exists_quaternion_overlap_contrast.

**Theorem 1.5 (Quadratic forms of the kernel over linearly ordered fields).**

$${(\forall a, b, n, x, w, \left(0 < a \land 0 < b\right) \Rightarrow 0 \le \operatorname{sum}\left(i, j, n, \operatorname{w}\left(i\right) \cdot \operatorname{K}\left(\operatorname{x}\left(i\right), \operatorname{x}\left(j\right)\right) \cdot \operatorname{w}\left(j\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.quadratic_forms_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients w(i) lie in a field in the lowest universe with a linear order that has a Boolean test, and the values of the kernel are sent into this field as numerator times inverse of the denominator. The points x(i) lie in U(a, b), and the sum runs over all pairs i, j below n.

This is Omega.OrderedRingOps.Laws.quadraticForm_nonneg with Omega.FieldOps.Laws.ratioCast_isRingMap and Omega.RationalQuat.kernel_separated.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.group_with_prescribed_readings`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.kernel_is_quarter_norm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.kernel_on_unit_group`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.quadratic_forms_nonnegative`
- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/UnitGroupReadings.readings_exist_iff`
