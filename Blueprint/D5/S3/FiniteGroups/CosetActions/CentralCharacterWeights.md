# Character weights on a central quotient

## Abstract

Character weights for left and right translations of a central quotient

Let C be a central subgroup of H and let s be a section of the quotient map from H to H/C. For a character of C, the left multiplier at x evaluates the correction from the chosen lift of gx to g times the chosen lift of x. The right weight at x with label t evaluates the correction from the chosen lift of xt to the product of the chosen lifts of x and t.

**Theorem 1.1 (Composition of left multipliers).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_mul`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multiplier for gh at x is the multiplier for g at the image of x under h, times the multiplier for h at x. The successive corrections multiply after cancelling the common lift of the destination.

**Theorem 1.2 (Compatibility with right translation weights).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.weight_mul_lambda`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.weight_mul_lambda` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The right weight at x times the left multiplier at xt equals the left multiplier at x times the right weight at the translate of x. Both routes multiply the lift of x on the left by g and on the right by the lift of t. Centrality moves the correction factors to the right of the common destination lift, which cancels before applying the character.

**Theorem 1.3 (The multiplier on the central subgroup).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_central`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_central` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A central subgroup element fixes every quotient element and its multiplier is its character at every point.

**Theorem 1.4 (The scalar relative to a fixed lift).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_eq_lift_mul`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_eq_lift_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two lifts a and g of the same quotient element have multipliers differing by the character of the subgroup correction from a to g. This scalar is independent of the source point.

**Theorem 1.5 (The scalar for a normalized section).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_eq_section_weight`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_eq_section_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the section sends the identity to the identity, the multiplier at the identity gives the scalar relative to the chosen section lift. The multiplier of that lift at x is the right weight with label x at the quotient image of g.

## References

- Truth anchor: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_central`
- Truth anchor: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_eq_lift_mul`
- Truth anchor: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_eq_section_weight`
- Truth anchor: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.lambda_mul`
- Truth anchor: `D5/S3/FiniteGroups/CosetActions/CentralCharacterWeights.weight_mul_lambda`
