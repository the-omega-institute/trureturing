# Periodic Images and Line Words

## Abstract

A radius-one rule compares its periodic images with its finite output words on the integer line.

**Theorem 1.1 (The line word count lies between two periodic image counts).**

$$\forall n \in \mathbb{N},\; a\left(n+1\right) \le b\left(n+1\right) \land b\left(n+1\right) \le a\left(n+3\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.ring_line_image_card_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite alphabet and a radius-one update that reads the left, center and right symbols. The function a counts distinct outputs on the ring of the indicated length. The function b counts distinct output words at that length on the integer line.

Repeat a ring input periodically on the line to realize the whole ring output as one word. Conversely, take the input window for a line word together with both exterior neighbors. On the resulting ring, deleting the two boundary output cells recovers the word. These maps give the lower and upper cardinality bounds.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.ring_line_image_card_bounds`
- Dependency: [D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns](Rule110/PeriodicColumns.md)
