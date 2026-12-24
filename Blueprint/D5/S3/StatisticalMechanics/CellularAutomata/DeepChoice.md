# Exact bit sensitivity of the parity choice rule

## Abstract

The choice rule compares shell and environment parity before reading the internal layers.

**Theorem 1.1 (Any single internal bit flips the balanced output).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.balanced_bit_flip`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.balanced_bit_flip` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The XOR of the layers changes by the same single-bit mask, which reverses its parity.

**Theorem 1.2 (The unbalanced output is independent of the internal layers).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.unbalanced_independence`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.unbalanced_independence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When shell and environment parity differ, the rule selects the shell parity.

**Theorem 1.3 (Every shell and environment bit has a sensitivity witness at positive depth).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.every_positive_depth_boundary_sensitivity`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.every_positive_depth_boundary_sensitivity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The one-layer witnesses extend to any larger depth by inserting layers of zeros.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.balanced_bit_flip`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.every_positive_depth_boundary_sensitivity`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/DeepChoice.unbalanced_independence`
