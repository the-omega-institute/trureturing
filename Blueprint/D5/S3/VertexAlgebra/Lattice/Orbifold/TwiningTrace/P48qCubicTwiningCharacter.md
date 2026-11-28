# The P48q Cubic Trace Characters

## Abstract

The normalized cubic twining and twisted trace series on P48q

**Definition 1.1 (Standard cubic lift on the full grade).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualFullGradeStandardLift`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualFullGradeStandardLift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite charge cutoff contains the support of the full Sugawara eigenspace and is stable under the cubic isometry. Transporting the restricted standard lift along this identification gives its action on the full eigenspace.

**Definition 1.2 (Trace on the full grade).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualFullGradeStandardLiftTrace`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualFullGradeStandardLiftTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficient at each integer grade is the linear trace of the standard cubic lift on that finite-dimensional Sugawara eigenspace.

**Theorem 1.3 (Fixed-charge convolution for the full trace).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_full_grade_trace_eq_fixed_occupation`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_full_grade_trace_eq_fixed_occupation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only fixed charges in the finite cutoff contribute. At each fixed charge, the trace counts sixteen-colour occupations whose energy is one third of the remaining grade after subtracting the charge energy.

**Definition 1.4 (Normalized full-grade trace term).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.traceTerm`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.traceTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each integer grade n, the actual standard cubic lift acts on the full Sugawara eigenspace. Its trace is multiplied by exp(2 pi i tau (n - 48/24)).

**Definition 1.5 (Actual cubic twining character).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualCubicTwiningCharacter`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualCubicTwiningCharacter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The character is the sum of the normalized full-grade trace terms over all integer grades.

**Definition 1.6 (Fixed-charge theta series).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixedChargeTheta`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixedChargeTheta` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The theta series sums exp(2 pi i tau E(a)) over the integral charges fixed by the cubic isometry, with E(a) equal to half of the original Gram square.

**Theorem 1.7 (Absolute convergence and the theta-eta formula).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_twining_character_eq_theta_div_eta`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_twining_character_eq_theta_div_eta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For complex tau with positive imaginary part, the actual cubic twining trace terms are absolutely summable. Their sum equals the fixed-charge theta series divided by eta(3 tau) to the sixteenth power.

The Gaussian bound for the positive P48q Gram controls the fixed-charge terms. The sixteen-colour occupation weights are absolutely summable at exp(2 pi i (3 tau)). The joint family groups by E(a) plus three times the occupation energy. Each fibre is the finite charge cutoff and occupation equation in the full-grade trace formula. Factoring the joint sum and evaluating the unsigned occupation series gives the eta factor, with 3 times 16/24 equal to the vacuum shift 48/24.

**Definition 1.8 (Integral fixed charges).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.FixedCharge`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.FixedCharge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The charges fixed by the standard cubic isometry in the integral P48q lattice.

**Theorem 1.9 (Dual of the fixed lattice).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_dual_iff_third_fixed_charge`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_dual_iff_third_fixed_charge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector in the complex fixed space pairs integrally with every fixed charge exactly when it is one third of an integral fixed charge. The integral norm image certificate identifies the numerators of the projected charges with the fixed lattice.

**Definition 1.10 (Fixed-lattice pairing divided by three).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixedChargePairing`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixedChargePairing` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The dual identification makes the original Gram pairing of two integral fixed charges divisible by three. The quotient defines the rescaled integral pairing.

**Theorem 1.11 (Even and positive divided pairing).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_charge_pairing_even_pos`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_charge_pairing_even_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The divided pairing has even square on each fixed charge and strictly positive square on each nonzero fixed charge.

**Theorem 1.12 (Inversion of the fixed-charge theta series).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_charge_theta_S`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_charge_theta_S` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the upper half-plane, the fixed-charge theta series at minus one over tau is its value at tau divided by nine, multiplied by the eighth power of minus i times tau divided by three.

Sixteen fixed integral rows with an identity column minor identify the fixed charges with integer coordinates. The dual identification proves that the divided coordinate Gram is unimodular, giving square-root determinant three to the eighth power for the original pairing. Reindexing by the divided Gram in the inverse-form theta series gives the argument tau divided by nine.

**Theorem 1.13 (S transform of the actual cubic twining character).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_twining_character_S`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_twining_character_S` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At minus one over tau, the normalized full-grade trace sum equals the fixed-charge theta series at tau divided by nine over the sixteenth power of eta at tau divided by three. The principal eta transformation at tau divided by three cancels the Poisson inversion factor.

**Definition 1.14 (Native twisted grade coefficient).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedTraceCoeff`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedTraceCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At index n the coefficient is the dimension of the eigenspace of the native twisted conformal zero mode at weight 16/9 + n/3.

**Theorem 1.15 (Weight fibre for the native coefficient).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_trace_coeff_eq_weight_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_trace_coeff_eq_weight_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient counts the pairs of a momentum and an occupation with the prescribed total conformal weight. The coefficient basis of the native eigenspace is indexed by this finite fibre.

**Theorem 1.16 (Identity trace on the native twisted grade).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_identity_trace_eq_weight_fiber_card`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_identity_trace_eq_weight_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The linear trace of the identity on the finite native twisted eigenspace equals the cardinality of its momentum and occupation fibre.

**Theorem 1.17 (Equality of the finite trace coefficients).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_trace_coeff_eq_actual_full_grade_trace`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_trace_coeff_eq_actual_full_grade_trace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each natural number k, the native twisted identity trace at conformal weight 16/9 + k/3 equals the actual untwisted twining trace at grade 3k. The integral norm image identifies the momentum numerators with the fixed charges. Both coefficient formulas count the same pairs of a fixed charge and a sixteen-colour occupation. Subtracting the twisted vacuum weight and multiplying by nine gives the untwisted grade.

**Definition 1.18 (Normalized twisted trace term).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedTraceTerm`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedTraceTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The identity trace at weight 16/9 + k/3 is multiplied by the exponential of 2 pi i tau times that weight minus the central charge shift 48/24.

**Definition 1.19 (Native cubic twisted character).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedCharacter`

*Formalization.* `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedCharacter` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The character sums the normalized twisted trace terms over the natural-number weight index.

**Theorem 1.20 (Absolute convergence and reindexing of the twisted trace).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_character_eq_twining`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_character_eq_twining` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For tau in the upper half-plane, the twisted trace converges absolutely and equals the untwisted twining character at tau divided by nine. The untwisted coefficients are supported on nonnegative multiples of three because every fixed charge has nonnegative energy divisible by three. At grade 3k, the untwisted phase at tau divided by nine uses the same exponent as the twisted phase at tau.

**Theorem 1.21 (S interchange of the actual cubic traces).**

Lean statement: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_trace_S_interchange`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_trace_S_interchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the upper half-plane, the twining character at minus one over tau equals the native twisted character at tau. Their common value is the fixed-charge theta series at tau divided by nine over the sixteenth power of eta at tau divided by three.

The native twisted character at minus one over tau equals the twining character at tau. Inversion preserves the upper half-plane and applying it twice returns tau.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.FixedCharge`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualCubicTwiningCharacter`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualFullGradeStandardLift`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actualFullGradeStandardLiftTrace`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_trace_S_interchange`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_twining_character_S`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_cubic_twining_character_eq_theta_div_eta`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.actual_full_grade_trace_eq_fixed_occupation`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixedChargePairing`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixedChargeTheta`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_charge_pairing_even_pos`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_charge_theta_S`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.fixed_dual_iff_third_fixed_charge`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedCharacter`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedTraceCoeff`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.nativeTwistedTraceTerm`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_character_eq_twining`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_identity_trace_eq_weight_fiber_card`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_trace_coeff_eq_actual_full_grade_trace`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.native_twisted_trace_coeff_eq_weight_fiber_card`
- Truth anchor: `D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicTwiningCharacter.traceTerm`
- Dependency: [D5/S3/VertexAlgebra/Lattice/LatticeSectorCharacterWeilCovariance](../../LatticeSectorCharacterWeilCovariance.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/Orbifold/P48qProjectedDual](../P48qProjectedDual.md)
- Dependency: [D5/S3/VertexAlgebra/Lattice/Orbifold/TwiningTrace/P48qCubicOscillatorTrace](P48qCubicOscillatorTrace.md)
