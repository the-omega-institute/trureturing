# Exact arbitrary-rank nested star twirl scalar certificates

## Abstract

Exact arbitrary-rank nested star twirl scalar certificates

**Theorem 1.1 (High-regime determinant factor).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The general uniform-other-state determinant factors into an explicit coefficient times p times one minus p.

**Theorem 1.2 (High-regime admissibility).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When m is at least R plus one, the decoder parameters are valid nonnegative probabilities and the determinant coefficient is nonnegative.

**Theorem 1.3 (High-regime determinant certificate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual high-regime parameters give a nonnegative determinant for every probability p in the unit interval.

**Theorem 1.4 (Low-regime exact perfect square).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The uniform-other-state determinant is an explicit scalar multiple of a squared linear polynomial for arbitrary coherent size.

**Theorem 1.5 (Low-regime parameter inequalities).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The low-region root relation forces decoder parameters into the unit interval and ensures the square coefficient is nonnegative.

**Theorem 1.6 (Low-regime determinant certificate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root relation and parameter inequalities certify the determinant at every probability p.

**Theorem 1.7 (Coherent generalized square identity).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_square`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product relation s v equals the number of other coordinates exactly cancels the cross terms.

**Theorem 1.8 (Coherent generalized bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The perfect square bounds the square-root coupling by the affine interpolation of v and s.

**Theorem 1.9 (Low-regime Rayleigh upper bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_rayleigh_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_rayleigh_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The generalized Rayleigh expression never exceeds the prescribed low-region root.

**Theorem 1.10 (Coherent extremizing probability is interior).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.pivot_range`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.pivot_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive s and v place the explicit extremizer strictly in the unit interval.

**Theorem 1.11 (Coherent generalized equality).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_attain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_attain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit extremizer annihilates the square and attains equality.

**Theorem 1.12 (Low-regime Rayleigh equality).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_rayleigh_attain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_rayleigh_attain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The prescribed positive root is attained by the explicit interior coherent witness.

**Theorem 1.13 (Radical root existence and admissibility).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.vRoot_data`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.vRoot_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit positive radical root lies between one and two and solves the required quadratic.

**Theorem 1.14 (Explicit low error satisfies its required root relation).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.lowError_data`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.lowError_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The radical parameter converts to an admissible scalar error and solves the exact product equation.

**Theorem 1.15 (Explicit low-regime determinant certificate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_certificate`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual radical error has a nonnegative determinant without assuming the root relation separately.

**Theorem 1.16 (Explicit low-regime Rayleigh upper bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_rayleigh_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_rayleigh_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual radical error bounds the generalized Rayleigh expression at every probability.

**Theorem 1.17 (Explicit low-regime Rayleigh attainment).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_rayleigh_attain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_rayleigh_attain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A strictly interior probability attains the radical error exactly.

**Theorem 1.18 (Orthogonal indistinguishability forces the high-regime error).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_error_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_error_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The m plus one actual success masses are each at least one minus the error and sum to at most one.

**Theorem 1.19 (Canonical spectral parameter and its quadratic).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonicalK_data`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonicalK_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical positive spectral parameter is strictly greater than both R and m plus one, and satisfies its exact quadratic.

**Theorem 1.20 (Canonical high-regime recovery is strictly worse).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_high_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_high_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical spectral parameter exceeds the inverse success of the optimal count decoder.

**Theorem 1.21 (Canonical low-regime exact scalar residual).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_residual`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The residual of the governing low-region product equation at canonical error is exactly R minus one times m times K minus one times K minus R divided by K cubed.

**Theorem 1.22 (Canonical low-regime recovery is strictly worse).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_low_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_low_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical residual is strictly positive, and the low-region product is monotone over the relevant positive range.

**Theorem 1.23 (Exact coherent-counting threshold polynomial).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The high-regime determinant coefficient has numerator m squared minus R m minus one and positive square denominator.

**Theorem 1.24 (The count-regime certificate is strictly negative below the threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_low`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_low` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integers m at most R the determinant coefficient evaluated at counting error is negative.

**Theorem 1.25 (The count-regime certificate is strictly positive above the threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_high`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_high` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For integers R at least two and m at least R plus one, the exact numerator is strictly positive.

**Theorem 1.26 (Finite weighted instrument route fidelity bound).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.weighted_route_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.weighted_route_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For normalized positive spectral weights and nonnegative subnormalized route rows, every cross-label coefficient is attenuated by inverse reference dimension. When the maximum spectral ratio is at most that dimension, their total cannot exceed reciprocal K.

**Theorem 1.27 (Exact finite perturbation numerator).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.perturb_numerator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.perturb_numerator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the canonical maximizing input the two perturbed denominators are one plus epsilon times their respective slopes. The difference from one is exactly the stated rational numerator, not merely a linear approximation.

**Theorem 1.28 (A strictly negative perturbation slope below the reference threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_negative_slope`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_negative_slope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive reference parameter strictly below K minus R plus one, the explicit hub-weight ratio makes the coefficient of beta negative, and an explicit positive beta gives strict decrease.

**Theorem 1.29 (Finite perturbation improves the canonical maximizing point).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_point_improves`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_point_improves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive epsilon satisfying denominator positivity and an exact absolute-product margin, the perturbed resolvent value is strictly less than one.

**Theorem 1.30 (Exact positive resolvent tangent gap).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.positive_resolvent_tangent_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.positive_resolvent_tangent_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The gap to the resolvent tangent is exactly a positive coefficient times the squared coordinate difference divided by positive denominators.

**Theorem 1.31 (Strict resolvent tangent inequality away from the tangent point).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.positive_resolvent_tangent_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.positive_resolvent_tangent_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct nonnegative coordinates give a strictly positive tangent gap, supplying the strictness used in the canonical maximizing-state uniqueness argument.

**Theorem 1.32 (Exact canonical reference maximizing probabilities).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_reference_pivot`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_reference_pivot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical hub probability is interior, the hub routing weight times its maximizing probability is reciprocal K, and the equally split nonhub probabilities are also reciprocal K.

**Theorem 1.33 (A negative perturbation slope admits a positive improving step).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_neg_slope_has_step`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_neg_slope_has_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit minimum of two positive rational bounds on epsilon yields positive denominators and strict improvement at the canonical maximizing input.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonicalK_data`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_high_strict`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_low_strict`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_reference_pivot`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.canonical_residual`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_attain`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_bound`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.coherent_square`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_certificate`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_rayleigh_attain`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.explicit_low_rayleigh_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_certificate`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_error_lower`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_factor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.high_parameters`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.lowError_data`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_certificate`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_factor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_parameters`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_rayleigh_attain`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.low_rayleigh_upper`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.perturb_numerator`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.pivot_range`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.positive_resolvent_tangent_gap`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.positive_resolvent_tangent_strict`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_neg_slope_has_step`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_negative_slope`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.reference_point_improves`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_high`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_low`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.threshold_polynomial`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.vRoot_data`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar.weighted_route_bound`
