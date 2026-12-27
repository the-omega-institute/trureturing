# Numerical observation of the fixed six-state word machine

## Abstract

The fixed six-state word program returns the numerical partial value through its complete tape.

**Theorem 1.1 (The word table returns exactly the numerical value).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_value_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_value_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unchanged two-sided loader installs the fixed source table and query. The terminal decoder reads the tag, ring and native result from the actual halted tape.

**Theorem 1.2 (Every physical halt has the right value).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_halt_value`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_halt_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful physical halt has a complete terminal payload. Its decoded value belongs to the fixed partial evaluator's result.

**Theorem 1.3 (Termination agrees without a decoder assumption).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_terminates_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_terminates_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original computation is defined exactly when the six-state word table returns a halt.

**Theorem 1.4 (The shared-exchange circuit gives the same value).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.circuit_value_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.circuit_value_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Replacing instruction selection leaves the original tape path, true halt and decoder unchanged.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.circuit_value_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_halt_value`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_terminates_iff`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal.word_value_iff`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagMacroSimulation](../../../../S0/Computability/WordNetwork/BiTagMacroSimulation.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalReduction](../../../../S0/Computability/WordNetwork/BiTagUniversalReduction.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick](CircuitTick.md)
