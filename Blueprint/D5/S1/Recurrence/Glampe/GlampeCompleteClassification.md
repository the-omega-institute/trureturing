# Glampe equation (9)-(10): complete classification

## Abstract

Complete classification of the actual Glampe et al. gibonacci polynomial multiplier problem.

Glampe, Joshi, Malla, Richey and Wright, Polynomial Identities for Generalized Fibonacci Sequences, arXiv:2610.15131v1, section 1 equations (9)-(10) and section 5. This exact native theorem enumerates every integer branch under the original nonzero seed and nonzero recurrence coefficients, arbitrary positive multiplier and characteristic-zero coefficient field. No assumed characteristic roots, multiplicative independence, approximate calculations or finite search replace any general proof. Actual suppliers cover geometric, repeated characteristic root, unit root, real reciprocal, periodic unit and nonunit torsion-ratio branches as well as both rational and irreducible residual obstructions. Direct Lean4.35 joint compilation of all exact supplier source and this final module passed; normal separate import and CI checks remain part of the repository workflow.

**Definition 1.1 (Classified).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.Classified`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.Classified` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Explicit ordered integer-only predicate, including every affirmative branch and no root or independence premises.

**Theorem 1.2 (remaining_nonunit_product).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.remaining_nonunit_product`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.remaining_nonunit_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outside the reciprocal and unit-periodic branches, the actual nonzero integer characteristic product is nonunit.

**Theorem 1.3 (remaining_nontorsion).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.remaining_nontorsion`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.remaining_nontorsion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The excluded torsion cases precisely cover all three possible ratio equations in the nonunit branch.

**Theorem 1.4 (actual_eq10_complete_classification).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.actual_eq10_complete_classification`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.actual_eq10_complete_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete original Eq9/10 gibonacci multiplier classification for every positive multiplier, all nonzero integer seeds and recurrence coefficients, and arbitrary characteristic-zero fields.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.Classified`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.actual_eq10_complete_classification`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.remaining_nontorsion`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeCompleteClassification.remaining_nonunit_product`
- Dependency: [D5/S1/Recurrence/Glampe/GlampeIrreducibleRecognition](GlampeIrreducibleRecognition.md)
- Dependency: [D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers](GlampePeriodicUnitMultipliers.md)
- Dependency: [D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition](GlampeRationalRootRecognition.md)
- Dependency: [D5/S1/Recurrence/Glampe/GlampeReciprocalRootRecognition](GlampeReciprocalRootRecognition.md)
- Dependency: [D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers](GlampeUnitRootMultipliers.md)
