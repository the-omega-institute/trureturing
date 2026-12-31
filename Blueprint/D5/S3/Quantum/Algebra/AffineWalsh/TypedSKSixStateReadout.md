# The bounded checker on the six-state tape

## Abstract

The fixed six-state table and its circuit return the bounded checker's complete result.

**Theorem 1.1 (The two controllers give the same observation).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.circuit_eq_table`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.circuit_eq_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The checker syntax and the submitted source fuel determine the same starting configuration for both controllers. At every outer fuel they agree, including exhaustion and the entire tape at a halt.

**Theorem 1.2 (Decode the source result from the terminal tape).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.halt_reads`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.halt_reads` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every actual halt of either controller has decision true and a complete tape whose numerical value encodes the bounded source observation. The inverse frame map returns the entire error or both the decision and its bits.

**Theorem 1.3 (Find the first sufficient outer fuel).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.first_budget_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.first_budget_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A search through successive outer fuels terminates because the submitted source computation has a finite budget and hence a value. Earlier budgets are exhausted. At the first successful budget both controllers have the same actual terminal tape, which gives the bounded observation.

**Theorem 1.4 (Recover the unbounded checker classification).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.checker_total_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.checker_total_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each bit string there is a source budget large enough for the original checker to finish. The six-state observations then give the same accepted type, rejected frame or malformed frame as the original checker.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.checker_total_readout`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.circuit_eq_table`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.first_budget_spec`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateReadout.halt_reads`
- Dependency: [D5/S0/Rewriting/TypedSKExecutableAcceptance](../../../../S0/Rewriting/TypedSKExecutableAcceptance.md)
- Dependency: [D5/S0/Rewriting/TypedSKRunCode](../../../../S0/Rewriting/TypedSKRunCode.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/BiTagSixStateUniversal](BiTagSixStateUniversal.md)
