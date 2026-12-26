# Control obstructions without halfword exchange

## Abstract

Exchange-free control terms share the packed XOR semantics and the A1 and A2 obstructions.

**Theorem 1.1 (Exchange-free evaluation agrees with packed XOR).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.eval_ontoAffineTerm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.eval_ontoAffineTerm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When no halfword exchange occurs, interpreting the term with the packed word XOR returns the same affine pair as the coordinatewise interpreter at every assignment.

**Theorem 1.2 (No NAND without exchange).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.nand_unrepresentable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.nand_unrepresentable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the four assignments using ordinary words 0 and 21, the required NAND output violates the affine four-corner equality in the lower half of the output word.

**Theorem 1.3 (No whole-word selection without exchange).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.select_unrepresentable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.select_unrepresentable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix the branch words to zero and identity. Both ordinary controls have zero multiplier, so the preserved input multiplier agreement excludes the two different output multipliers.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.eval_ontoAffineTerm`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.nand_unrepresentable`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/NoExchangeControl.select_unrepresentable`
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AffineTermShift](AffineTermShift.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/AxisTermLocality](AxisTermLocality.md)
