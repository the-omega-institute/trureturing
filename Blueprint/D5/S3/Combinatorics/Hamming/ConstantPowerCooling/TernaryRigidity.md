# Common support

## Abstract

Ternary differences on the Fano plane.

**Theorem 1.1 (Rigidity of normalized rows).**

Lean statement: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity.ternary_rigidity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity.ternary_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume each unequal pair of ternary rows differs by a constant on exactly three positions of total pair weight seven. Two distinct supports would force opposite nonzero differences, so their union would have more than three nonzero entries in the row difference. For any common triple of Fano lines, either the concurrent point or the omitted point cannot have pair weight seven against another row. Hence all rows coincide.

## References

- Truth anchor: `D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TernaryRigidity.ternary_rigidity`
- Dependency: [D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance](SlopeBalance.md)
