# The largest difference of two nonnegative readings

## Abstract

The exact range of the difference of two nonnegative entries in a normalized form on three points, and in a form on five points with two transported points.

The form on three points has diagonal entries one, the entry r between the first two points and the readings a and b between these points and the third one.

The form on five points adds two transported points. In the order x, y, z, w, v the rows of its matrix are (1, t, a, b, e), (t, 1, b, c, a), (a, b, 1, t, t), (b, c, t, 1, s) and (e, a, t, s, 1), and five(x, y, z, w, v) is its value at these weights.

An ordered ring means a linearly ordered commutative ring. It is given by its operations, a relation that plays the part of equality and up to which the laws hold, and an order. The integers and the exact finite ratios, compared by value, are examples.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Three points over an ordered ring).**

$${(\forall r, d, {(\exists a, b, \left(\left(0 \le a \land 0 \le b\right) \land a - b = d\right) \land {(\forall x, y, z, 0 \le x^{2} + y^{2} + z^{2} + 2 \cdot \left(r \cdot x \cdot y + a \cdot x \cdot z + b \cdot y \cdot z\right))})} \Leftrightarrow r^{2} + d^{2} \le 1)}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast.three_point_contrast_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sign of r is arbitrary, and no division is used.

This is Omega.OrderedRingOps.exists_nonnegative_readings_iff.

**Theorem 1.2 (Five points over an ordered field).**

$${(\forall t, d, q, \left(0 \le t \land q = d^{2}\right) \Rightarrow \left({(\exists a, b, c, e, s, \left(\left(\left(\left(\left(0 \le a \land 0 \le b\right) \land 0 \le c\right) \land 0 \le e\right) \land 0 \le s\right) \land a - b = d\right) \land {(\forall x, y, z, w, v, 0 \le \operatorname{five}\left(x, y, z, w, v\right))})} \Leftrightarrow \left(\left(\left(2 \cdot t \le 1 \Rightarrow q \le \left(1 - t^{2}\right)^{2}\right) \land \left(\left(1 < 2 \cdot t \land \left(2 \cdot t - 1\right)^{2} \le 4 \cdot \left(1 - t^{2}\right)\right) \Rightarrow 16 \cdot q \le \left(5 - 4 \cdot t\right)^{2}\right)\right) \land \left(\left(1 < 2 \cdot t \land 4 \cdot \left(1 - t^{2}\right) < \left(2 \cdot t - 1\right)^{2}\right) \Rightarrow q \le \left(2 \cdot t - 1\right)^{2} \cdot \left(1 - t^{2}\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast.five_point_contrast_iff_of_inverses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here every positive element of the ordered ring is assumed to have an inverse. The bound is written without denominators. For t > 1 neither side holds.

This is Omega.OrderedRingOps.exists_transported_readings_iff_cap.

**Theorem 1.3 (Five points over the rational numbers).**

$${(\forall t, d, 0 \le t \Rightarrow \left({(\exists a, b, c, e, s, \left(\left(\left(\left(\left(0 \le a \land 0 \le b\right) \land 0 \le c\right) \land 0 \le e\right) \land 0 \le s\right) \land a - b = d\right) \land {(\forall x, y, z, w, v, 0 \le \operatorname{five}\left(x, y, z, w, v\right))})} \Leftrightarrow \left(\left(\left(t \le \frac{1}{2} \Rightarrow d^{2} \le \left(1 - t^{2}\right)^{2}\right) \land \left(\left(\frac{1}{2} < t \land \left(t - \frac{1}{2}\right)^{2} \le 1 - t^{2}\right) \Rightarrow d^{2} \le \left(\frac{5}{4} - t\right)^{2}\right)\right) \land \left(\left(\frac{1}{2} < t \land 1 - t^{2} < \left(t - \frac{1}{2}\right)^{2}\right) \Rightarrow d^{2} \le \left(2 \cdot t - 1\right)^{2} \cdot \left(1 - t^{2}\right)\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast.five_point_contrast_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All quantities are rational numbers. The bound t ≤ 1 is not assumed, and for t > 1 neither side holds.

This is Omega.FiniteRatio.exists_transported_readings_iff.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast.five_point_contrast_iff`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast.five_point_contrast_iff_of_inverses`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/NonnegativeReadingContrast.three_point_contrast_iff`
