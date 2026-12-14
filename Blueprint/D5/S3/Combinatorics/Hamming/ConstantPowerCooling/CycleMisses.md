# A shared miss on a cycle

## Abstract

One possible gap in a six-cycle still forces a common missed neighbor.

**Theorem 1.1 (Propagating equality along the remaining path).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CycleMisses.cycle_miss_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CycleMisses.cycle_miss_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each edge except possibly one identifies its endpoint labels. The remaining path visits all six vertices, so all labels agree. At least 29 distinct points then miss the same label, contradicting the assumed bound of 21. The packing argument supplies the labels and both cardinality bounds.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CycleMisses.cycle_miss_obstruction`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
