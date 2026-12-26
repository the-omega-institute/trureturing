# The three-word restriction on control

## Abstract

With only composition, exchange, and constants 0 and 21, NAND and selection are impossible.

Starting from ordinary Boolean words, the operations preserve the three states zero, the constant at the all-ones cell, and identity. Put zero below the other two states and leave those two incomparable. Composition and exchange preserve this order, so every fixed term in the restricted language preserves it.

**Theorem 1.1 (No NAND with restricted constants).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl.nand_unrepresentable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl.nand_unrepresentable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the second input to 21. When the first input rises from 0 to 21, the required output falls from 21 to 0.

**Theorem 1.2 (No full selection with restricted constants).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl.select_unrepresentable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl.select_unrepresentable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the two branch words to be 21 and 0. As the control rises from 0 to 21 the required result falls from 21 to 0.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl.nand_unrepresentable`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/RestrictedControl.select_unrepresentable`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality](AxisTermLocality.md)
