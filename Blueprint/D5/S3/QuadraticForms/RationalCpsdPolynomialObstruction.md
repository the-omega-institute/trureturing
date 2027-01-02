# Exterior conjugates obstruct finite rational CPSD holonomy

## Abstract

RationalCpsdPolynomialObstruction

This module kernel-checks the matrix spectral obstruction underlying source-theories #2117 and the promised-real switch #2121. It proves the literal rational quintic and sextic irreducible, proves exterior real roots, derives the Chebyshev identities from actual rational inverse matrices, and uses positive-definite real matrix congruence to bound the spectrum of their sum. The quintic relation excludes every finite nonempty rational width; the sextic switch forces its involution to be negative identity. The full labelled Gram graph construction, recovery of these holonomy matrices from arbitrary CPSD factors, equality of the two positive model Grams, and the computability-theoretic reduction remain in the independently audited written dossiers, not additional Lean claims.

**Theorem 1.1 (Exterior polynomial roots lift to real eigenvectors).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.conjugate_eigenvector`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.conjugate_eigenvector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The irreducible monic rational annihilator equals the actual minimal polynomial, which divides the rational characteristic polynomial. Coefficient mapping and a determinant-zero kernel give the displayed nonzero real eigenvector.

**Theorem 1.2 (Positive matrix forms are nonnegative).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uses the genuine real matrix positive-definite predicate and its quadratic form.

**Theorem 1.3 (Quadratic scaling of the matrix metric).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_smul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_smul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual dot-product matrix form scales by the square of the real scalar.

**Theorem 1.4 (Parallelogram identity).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_parallelogram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_parallelogram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expands the literal matrix quadratic form on the sum and difference of arbitrary vectors.

**Theorem 1.5 (Matrix congruence preserves the metric).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_isometry`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_isometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equation U transpose times G times U equals G implies preservation of the actual quadratic form.

**Theorem 1.6 (Real eigenvalues lie between minus two and two).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.isometry_sum_eigenvalue_bound`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.isometry_sum_eigenvalue_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the parallelogram identity to the two transported vectors and positivity to their difference.

**Theorem 1.7 (Universal exterior-conjugate matrix obstruction).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.no_rational_isometry_sum_annihilator`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.no_rational_isometry_sum_annihilator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No nonempty rational matrix pair preserving one positive real metric can have an irreducible annihilator of their sum with a real root above two.

**Theorem 1.8 (Irreducibility of the actual quintic).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5Q_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5Q_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All six monic degree-one and degree-two divisors over the field with two elements are excluded by exact Bezout identities. Monic reduction and Gauss transfer establish rational irreducibility.

**Theorem 1.9 (Literal quintic is monic).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5Q_monic`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5Q_monic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer polynomial has its displayed leading coefficient and the rational embedding preserves monicity.

**Theorem 1.10 (A sign change forces an exterior root).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.outside_root_of_sign_change`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.outside_root_of_sign_change` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Intermediate value theorem on the real coefficient map gives a root strictly above two and at most three.

**Theorem 1.11 (Exterior root of the quintic).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5_outside_root`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5_outside_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact polynomial values at two and three have opposite signs.

**Theorem 1.12 (Exterior root of the sextic).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p6_outside_root`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p6_outside_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual switch polynomial has exact values minus one fifth and three hundred nineteen at the endpoints.

**Theorem 1.13 (Recurrence for actual inverse transports).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.inverse_power_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.inverse_power_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication of the sum of two inverse matrices into their powers gives the Chebyshev recurrence.

**Theorem 1.14 (Quintic annihilator from literal parallel-edge holonomy).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.fifth_annihilator`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.fifth_annihilator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expands the actual inverse powers and uses the rational fifth-power relation, rather than assuming a polynomial annihilator.

**Theorem 1.15 (All finite rational widths excluded by quintic holonomy).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.no_p5_holonomy`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.no_p5_holonomy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combines the literal fifth-power identity, exact irreducibility and the exterior root with the positive matrix metric, uniformly over all nonempty finite dimensions.

**Theorem 1.16 (Irreducibility of the actual sextic).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p6Q_irreducible`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p6Q_irreducible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite-field AdjoinRoot argument excludes each possible irreducible factor of degree at most three by exact Frobenius remainders and Bezout identities modulo seven. Primitive integral lifting and Gauss transfer establish the literal rational switch polynomial.

**Theorem 1.17 (Exterior annihilator evaluation has a left inverse).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.exterior_annihilator_left_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.exterior_annihilator_left_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exterior-root spectral contradiction excludes divisibility of the characteristic polynomial. Irreducibility gives a Bezout identity; Cayley-Hamilton evaluates it to a left inverse in the actual rational matrix algebra.

**Theorem 1.18 (Sixth inverse-transport expansion).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.sixth_expansion`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.sixth_expansion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Iterate the actual inverse-power recurrence to compute the degree-six Chebyshev expression.

**Theorem 1.19 (Literal sextic switch equation).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.sixth_switch_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.sixth_switch_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sextic evaluation is exactly three fifths times the difference between the involution matrix and identity.

**Theorem 1.20 (Rational switch forces negative identity).**

Lean statement: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.promised_real_switch_forces_negative`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.promised_real_switch_forces_negative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exterior-root left inverse and the actual involution square identity force the involution to equal negative identity. No assumed rational eigenspace basis or factor rank is needed.

## References

- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.conjugate_eigenvector`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.exterior_annihilator_left_inverse`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.fifth_annihilator`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.inverse_power_recurrence`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.isometry_sum_eigenvalue_bound`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_isometry`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_nonneg`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_parallelogram`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.metricQ_smul`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.no_p5_holonomy`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.no_rational_isometry_sum_annihilator`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.outside_root_of_sign_change`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5Q_irreducible`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5Q_monic`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p5_outside_root`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p6Q_irreducible`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.p6_outside_root`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.promised_real_switch_forces_negative`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.sixth_expansion`
- Truth anchor: `D5/S3/QuadraticForms/RationalCpsdPolynomialObstruction.sixth_switch_polynomial`
