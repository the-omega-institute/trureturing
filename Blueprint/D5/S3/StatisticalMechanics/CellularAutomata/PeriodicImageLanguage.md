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

**Theorem 1.2 (Every periodic image occurs on the line).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.ring_image_subset_line_words`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.ring_image_subset_line_words` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any alphabet and any radius-one rule, every output of a ring of positive length occurs as an output word of that length on the integer line. Repeat the input periodically, in both directions.

**Theorem 1.3 (Line words are exactly the interiors of longer ring images).**

Lean statement: `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.line_words_eq_ring_interior`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.line_words_eq_ring_interior` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any alphabet, any radius-one rule and any nonnegative length N, the set of length-N output words on the line equals the set of ring outputs of length N plus two with their first and last cells removed. Restricting a line input and extending a ring input give the two directions.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.line_words_eq_ring_interior`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.ring_image_subset_line_words`
- Truth anchor: `D5/S3/StatisticalMechanics/CellularAutomata/PeriodicImageLanguage.ring_line_image_card_bounds`
- Dependency: [D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns](Rule110/PeriodicColumns.md)
