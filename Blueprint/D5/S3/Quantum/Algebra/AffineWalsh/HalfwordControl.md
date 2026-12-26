# Halfword control for whole-word selection and NAND

## Abstract

Halfword exchange produces controls for whole-word selection and closed NAND.

The extra halfword exchange interchanges scale and shift and applying it twice restores the input. The ordinary Boolean codes are 0 and 21. Exchange yields the zero operation and the identity operation, with codes 0 and 1344. The composition convention applies the right operand first.

**Theorem 1.1 (Selection and evaluation).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl.select_logicWord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl.select_logicWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The control word 0 (false) selects the entire first word. The control word 21 (true) selects the entire second word. This holds for any pair of affine words. Evaluating the selected word at any cell gives the value of that branch at the same cell.

**Theorem 1.2 (Closed ordinary-code NAND).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl.nand_logicWord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl.nand_logicWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two Boolean inputs, the fixed expression returns the ordinary code of their NAND. The outputs for the ordered input-code pairs (0, 0), (0, 21), (21, 0) and (21, 21) are respectively 21, 21, 21 and 0.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl.nand_logicWord`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/HalfwordControl.select_logicWord`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/PackedWordXor](PackedWordXor.md)
