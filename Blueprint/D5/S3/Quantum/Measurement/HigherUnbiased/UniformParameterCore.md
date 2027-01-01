# Uniform triple hierarchy: rational parameter and positive matrix Bernstein core

## Abstract

Exact root parameter coverage, full outcome contrast covariance, and positive rational matrix Bernstein realization.

Designolle and Farkas, arXiv:2609.20728v1, Conjecture 10, predict the asymptotic selected-outcome SOS value. The accompanying exact rational certificate proves the uniform degree-four lower direction for all integer outcome counts at least five; the previous all-level upper theorem, three-outcome exact certificate, credited Ganz four-outcome result, and elementary binary parent close its entire three-setting slice. This native module checks the actual continuous parameter coverage, the cubic identity and unique positive branch, the full ordered contrast kernel, and the positive rational matrix Bernstein congruence used in the exact checker. The 1121 complete polynomial identities and 650 positive-definite Bernstein coefficient matrices are separately exact-arithmetic verified, not claimed in this module as individually Lean checked.

**Theorem 1.1 (The actual rational parameter satisfies the selected-sum cubic).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.rational_cubic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.rational_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Substitute the displayed outcome and positive-root functions, clear their nonzero denominators, and verify a polynomial identity.

**Theorem 1.2 (Positive parameter gives positive outcome value).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.outcome_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.outcome_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both factors in the denominator are positive for a positive real parameter.

**Theorem 1.3 (The parameterized selected-sum root is positive).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.positiveRoot_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.positiveRoot_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared parameter and its positive quadratic shift give the claimed positive root.

**Theorem 1.4 (The rational upper parameter endpoint covers five outcomes).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.endpoint_outcome_lt_five`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.endpoint_outcome_lt_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The outcome value at 49/50 is strictly smaller than five by exact rational arithmetic.

**Theorem 1.5 (Every outcome parameter at least five occurs inside the certified interval).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.exists_parameter`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.exists_parameter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the intermediate value theorem on the literal continuous polynomial v^4(v^2+6), which starts at zero and exceeds 32/5 at 49/50. A positive target excludes the zero endpoint.

**Theorem 1.6 (The selected-sum cubic has at most one positive solution).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.positive_cubic_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.positive_cubic_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive solution has square greater than 3/n; factoring the difference of two cubic equations gives a strictly positive second factor, so their roots agree.

**Theorem 1.7 (The actual ordered-pair contrast covariance).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two finite outcome labels, expand the products of differences of Kronecker indicators and sum exactly over both ordered slots.

**Theorem 1.8 (The weighted full outcome contrast gives the centered kernel).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize the exact ordered-pair covariance by twice the positive outcome cardinality. This is the delta-minus-uniform kernel of the concrete full-permutation SOS average.

**Theorem 1.9 (Diagonal pairs vanish from the full contrast average).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_distinct_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_distinct_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The omitted diagonal pair has exactly zero contrast, so summing over distinct ordered slots gives the identical finite covariance.

**Theorem 1.10 (The actual distinct-pair average with its standard-sector weight).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.distinct_pair_average_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.distinct_pair_average_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two-slot full outcome average divides by n(n−1); multiplying by (n−1)/2 yields precisely the centered delta-minus-uniform kernel.

**Theorem 1.11 (Nonnegative weights of total mass one preserve actual matrix positive definiteness).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.weighted_posDef`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.weighted_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive weight exists; its strictly positive definite matrix and the remaining positive semidefinite terms give a strictly positive definite total.

**Theorem 1.12 (Literal Bernstein weights are nonnegative).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernsteinWeight_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernsteinWeight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the closed unit interval every factor of the binomial-power weight is nonnegative.

**Theorem 1.13 (Bernstein weights sum to one exactly).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernsteinWeight_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernsteinWeight_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate the library Bernstein-polynomial sum identity at the actual real argument.

**Theorem 1.14 (Positive Bernstein coefficient matrices give a positive matrix on the whole interval).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_matrix_posDef`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_matrix_posDef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the actual finite positive-matrix weighted sum theorem to the nonnegative unit-mass Bernstein weights.

**Theorem 1.15 (Positive Bernstein scalar coefficients give a positive denominator).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_denominator_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_denominator_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At least one Bernstein weight is positive and all others are nonnegative; all scalar coefficients are strictly positive.

**Theorem 1.16 (Rational Bernstein matrix congruence is positive semidefinite).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_rational_congruence_posSemidef`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_rational_congruence_posSemidef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numerator is positive definite, the actual rectangular real matrix congruence is positive semidefinite, and the verified positive denominator preserves that property. No invertibility hypothesis is imposed.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernsteinWeight_nonneg`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernsteinWeight_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_denominator_pos`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_matrix_posDef`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.bernstein_rational_congruence_posSemidef`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_distinct_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_kernel`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.contrast_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.distinct_pair_average_kernel`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.endpoint_outcome_lt_five`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.exists_parameter`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.outcome_pos`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.positiveRoot_pos`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.positive_cubic_unique`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.rational_cubic`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.weighted_posDef`
