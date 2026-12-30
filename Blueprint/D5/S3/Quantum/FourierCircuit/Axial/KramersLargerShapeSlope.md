# Universal larger-neighbor shape slope negativity

## Abstract

KramersLargerShapeSlope

**Theorem 1.1 (Positive skew is bounded by the literal upper support margin).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.centered_support_skew_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.centered_support_skew_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three centered real numbers bounded above by a nonnegative margin, their product is at most one quarter of the cube of that margin. All sign patterns are included, and this bound is consumed by the variance-slope inequality below.

**Theorem 1.2 (Exact larger-neighbor slope expression is negative).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.larger_shape_slope_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.larger_shape_slope_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual complementary Heron expressions and strict centered-discriminant inequality bound both component mode slopes. Together with the literal centered support skew bound, this proves strict negativity of the displayed larger-neighbor variance-slope expression at a mean of at least one half. The derivative expression itself is the paper's explicit differentiation at fixed normalized skew and mean; HasDerivAt is not asserted here.

**Theorem 1.3 (Protected component profile supplies the negative slope).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_component_larger_shape_slope_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_component_larger_shape_slope_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual complex component row uses the protected mean, variance and skew definitions of KramersAnchorShapeElimination. Positive discriminant gives positive variance; the literal support bound and centered product discharge the scalar hypotheses with the actual normalization scale.

**Theorem 1.4 (Actual complementary rows remove the mean chart restriction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_complementary_larger_shape_slope_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_complementary_larger_shape_slope_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The final theorem uses literal complementary squared masses and protected centered profile definitions. Exchanging the component rows negates skew and complements mean, preserves variance and discriminant, interchanges Heron gates and leaves the larger-shape slope expression unchanged. It covers every mean in the physical interval. The actual Fourier tensor attachment identifying this expression as the larger-neighbor shape derivative, and the implication for corank-one quaternionic extension criticalities, remain written mathematics; no quartet exclusion is asserted.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_complementary_larger_shape_slope_neg`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.actual_component_larger_shape_slope_neg`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.centered_support_skew_upper`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/Axial/KramersLargerShapeSlope.larger_shape_slope_neg`
- Dependency: [D5/S3/Quantum/FourierCircuit/Axial/KramersAnchorShapeElimination](KramersAnchorShapeElimination.md)
