# Four-corner obstruction without composition

## Abstract

XOR and halfword exchange preserve the four-corner sum and cannot realize NAND or selection.

**Theorem 1.1 (Preservation of an XOR parallelogram).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.eval_rectangle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.eval_rectangle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every fixed term using XOR and exchange, if four assignments give equal XOR sums along both diagonals at every variable, their output words do so as well.

**Theorem 1.2 (No NAND without composition).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.nand_unrepresentable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.nand_unrepresentable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four Boolean assignments satisfy the input condition, but NAND has three outputs coded 21 and one output coded 0, yielding different diagonal sums.

**Theorem 1.3 (No whole-word selection without composition).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.select_unrepresentable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.select_unrepresentable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Feed the first branch the code 21 and the second branch the XOR of 21 and the second Boolean input. The resulting four outputs have the NAND obstruction.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.eval_rectangle`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.nand_unrepresentable`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/NoCompositionControl.select_unrepresentable`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality](AxisTermLocality.md)
