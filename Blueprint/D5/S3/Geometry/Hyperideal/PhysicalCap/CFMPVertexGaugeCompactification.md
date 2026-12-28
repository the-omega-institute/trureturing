# Actual mixed-angle inverse positivity and face vertex-gauge synchronization

## Abstract

CFMPVertexGaugeCompactification

**Theorem 1.1 (Inverse angular numerator factorization).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.inverse_numerator_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.inverse_numerator_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual original numerator under complementary angular slot relabeling has the exact positive-factor form used at mixed boundary.

**Theorem 1.2 (Actual inverse angular offdiagonal cofactor).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_offdiag_cofactor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_offdiag_cofactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original complementary angular Gram adjugate offdiagonal entry equals the relabeled inverse length numerator.

**Theorem 1.3 (Actual angular diagonal vertex cofactor).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_diagonal_cofactor`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_diagonal_cofactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected actual angular Gram adjugate diagonal is negative of the original three-incident-angle polynomial.

**Theorem 1.4 (Strict positive inverse numerator at mixed angle boundary).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.inverse_numerator_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.inverse_numerator_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real positive dihedral angles satisfying the stated weak vertex sum inequalities, the actual inverse cosh numerator is strictly positive, including equality at ideal vertices.

**Theorem 1.5 (Strict angular cofactor positivity).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_offdiag_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_offdiag_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected actual angular Gram adjugate entry is strictly positive under the same weak vertex angle inequalities.

**Theorem 1.6 (Actual angular complementary minor identity).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_selected_jacobi`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_selected_jacobi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected inverse numerator and the two vertex polynomials satisfy the exact angular determinant identity.

**Theorem 1.7 (Nonsingular ideal boundary angular determinant).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_det_negative_of_ideal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_det_negative_of_ideal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the selected vertex polynomial vanishes, complementary sine-square factor and inverse numerator are positive, then the actual angular Gram determinant is strictly negative.

**Theorem 1.8 (Actual positive-angle ideal determinant sign).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.mixed_positive_angle_ideal_det`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.mixed_positive_angle_ideal_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real positive-angle hypothesis and weak vertex constraints imply the actual angular Gram determinant is strictly negative when the selected ideal vertex polynomial vanishes.

**Theorem 1.9 (Exact three-edge corner gauge recovery).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_recover`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three pair sums recover each corner parameter by the exact half-sum difference formula.

**Theorem 1.10 (Additive shared-face synchronization).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_sync`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_sync` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of three corresponding corner pair sums forces equality of the three individual corner parameters.

**Theorem 1.11 (Positive multiplicative decoration synchronization).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_positive_product_sync`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_positive_product_sync` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three matching positive vertex factor products across a face force equality of the individual positive factors.

**Theorem 1.12 (Corner gauge convergence from pair-sum convergence).**

Lean statement: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under an arbitrary filter, convergence of the three local pair sums to finite limits yields convergence of each corner gauge to the exact half-sum expression. The global face-occurrence graph and analytic compactification are separately established in the written source.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_det_negative_of_ideal`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_diagonal_cofactor`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_offdiag_cofactor`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_offdiag_positive`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.angular_selected_jacobi`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_recover`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_sync`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_additive_tendsto`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.face_positive_product_sync`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.inverse_numerator_factor`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.inverse_numerator_positive`
- Truth anchor: `D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPVertexGaugeCompactification.mixed_positive_angle_ideal_det`
- Dependency: [D5/S3/Geometry/Hyperideal/OriginalCosineDeterminantInterface](../OriginalCosineDeterminantInterface.md)
