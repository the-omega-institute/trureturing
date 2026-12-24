# From biplane classification to a packing bound

## Abstract

A reduction to five biplane classes.

**Theorem 1.1 (The five designs).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.examples_valid`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.examples_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each support has 56 rows of width 56 and weight 11. Distinct positions have intersection weight two.

**Theorem 1.2 (Distinct isomorphism classes).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.examples_separate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.examples_separate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Row permutations and permutations of bit positions preserve the four-row count. Its five values are distinct.

**Theorem 1.3 (A conditional ten-point witness).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.five_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.five_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that among five valid mask designs and a sixth design on a point set, two are isomorphic. Applying this to the five examples forces a match with the sixth design, which transports the ten-point witness.

**Theorem 1.4 (A conditional packing bound).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.five_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.five_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same classification hypothesis, a linear packing of eleven-element blocks on 112 points preserved by a fixed-point-free involution has at most 102 blocks. The classification hypothesis remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.examples_separate`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.examples_valid`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.five_bound`
- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveClasses.five_cover`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FourRowCount](FourRowCount.md)
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover](TenPointCover.md)
