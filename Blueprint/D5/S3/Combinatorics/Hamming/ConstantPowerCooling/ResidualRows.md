# Rows meeting the residual block

## Abstract

Full point witnesses force all rows to meet the residual block.

**Theorem 1.1 (At most one missed point per meeting row under the avoidance hypothesis).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualRows.residual_rows_meet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualRows.residual_rows_meet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A full point must miss a point of each block disjoint from its row. Thus a full witness missing a specified point outside the residual block lies on a row meeting that block. If some row avoids it, assume each meeting row has a disjoint partner distinct from the common block. Its intersection with the common block then contains all specified points witnessed on that row. Linearity permits at most one, so seven meeting rows cannot serve eight points.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ResidualRows.residual_rows_meet`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking](CliquePacking.md)
