# Contextual gluing and selected-parent SOS dual bounds

## Abstract

Exact centered-outcome tensor independence and local-functional universal-parent dual identity.

Designolle, arXiv:2509.10381v4, Section VI.B Eq. (49), asks whether the selected-outcome sum-of-squares hierarchy converges to the physical optimum, naming three three-outcome measurements as its smallest open case. Designolle and Farkas, arXiv:2609.20728v1, Conjecture 10, make a separate assertion about the polynomial hierarchy value. The accompanying analytic theorem and exact arithmetic certificate establish the all-level triple upper direction, the exact three-outcome hierarchy value, and a strict uniform gap to the physical optimum. This native module checks the literal coordinate independence, constructive value-extension, and local functional evaluation mechanisms; the analytic marginal representation, complete free-product gluing, positivity of the stored cubic-field matrices, and physical weak-star/GNS argument remain separate written/exact-replay results, not claims of full kernel formalization.

**Theorem 1.1 (The actual centered outcome coordinates sum to zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The retained outcome vectors are the coordinate basis and the omitted outcome is their negative sum.

**Theorem 1.2 (Exactly one occurrence has the constant-coefficient relation).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_relation`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_relation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The only linear relations among the centered outcome values are scalar multiples of their zero-sum relation.

**Theorem 1.3 (Two or more occurrences isolate every selected outcome).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensor_relation_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensor_relation_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A mixed coordinate annihilates every retained outcome but not the omitted outcome. Constant coordinates then isolate the retained outcomes one by one.

**Theorem 1.4 (The actual repeated centered coordinate tensors are linearly independent).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensor_linearIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensor_linearIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For at least three outcomes and at least two occurrences, the coefficient-relation theorem yields ordinary linear independence over a field, including the real coordinate realization.

**Theorem 1.5 (Mixed-minus-constant probes give the exact dual coordinate family).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensorProbe_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensorProbe_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The omitted outcome probe uses the inverse of its nonzero mixed coordinate; subtracting the mixed evaluation from a constant coordinate isolates a retained outcome.

**Theorem 1.6 (An arbitrary non-singleton selected-value prescription extends linearly).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensorExtension_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensorExtension_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite sum of the actual dual coordinate probes realizes any prescribed values exactly on the repeated tensors.

**Theorem 1.7 (Singleton value extension is equivalent to its zero-sum consistency).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_value_extension`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_value_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Necessity uses the literal centered zero-sum vector identity. Sufficiency constructs the extension from the retained coordinate projections.

**Theorem 1.8 (The actual regrouped three-setting selected coordinate tensors are independent).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.selectedTripleTensor_linearIndependent`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.selectedTripleTensor_linearIndependent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each setting occurring at least twice, successively apply its mixed-coordinate independence theorem to eliminate the coefficients. This proves independence simultaneously across the three repeated settings.

**Theorem 1.9 (Concrete marginal functional sums reindex over selected strings).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextMarginal_functional_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextMarginal_functional_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum the functional on the actual marginal over setting and outcome, exchange the finite sums, and isolate the unique outcome selected by each string.

**Theorem 1.10 (Normalized selected parents satisfy the exact contextual dual identity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_dual_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_dual_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference between the unit functional and the visibility is exactly the sum of selected-parent dual terms and local marginal residual terms, under the literal normalization conditions.

**Theorem 1.11 (Local evaluation nonnegativity is sufficient for the upper bound).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_dual_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_dual_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The regrouping identity and separate nonnegativity of its two finite sums prove the upper bound without requiring globally positive functionals.

**Theorem 1.12 (A functional nonnegative on admissible Hermitian squares is nonnegative on their finite SOS).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.localSOS_functional_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.localSOS_functional_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The amplitude domain is an actual set of algebra elements, not an abstract positivity conclusion; linearity and finite nonnegative summation prove the claim.

**Theorem 1.13 (Selected-parent and local marginal SOS imply the contextual upper bound).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_localSOS_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_localSOS_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Separate amplitude domains and their squarewise positivity suffice. No globally positive dual functional or full-algebra parent Gram certificate is assumed, matching the locality of the restricted hierarchy.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_relation`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredCoordinate_value_extension`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensorExtension_eval`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensorProbe_eval`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensor_linearIndependent`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.centeredTensor_relation_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextMarginal_functional_sum`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_dual_identity`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_dual_upper`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.contextual_localSOS_upper`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.localSOS_functional_nonneg`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.selectedTripleTensor_linearIndependent`
