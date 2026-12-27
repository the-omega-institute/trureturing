# The six-state circuit drives the word network

## Abstract

The fixed two-word controller preserves all six-state ticks and bounded runs.

**Theorem 1.1 (The same tick on every configuration).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick.circuitTick_eq_tick`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick.circuitTick_eq_tick` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Test the state before the scanned symbol. On valid inputs the fixed two-word controller returns the serialized reference instruction. Decoding those two words selects the same movement, clean halt, or next state. The original tape update and observation specify the complete tape, including a cell that will only be checked when next scanned.

**Theorem 1.2 (The same result for every fuel budget).**

Lean statement: `D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick.circuitRun_eq_run`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick.circuitRun_eq_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With zero fuel both runs return no observation. Otherwise each pair of ticks agrees. A next state reduces the remaining fuel by one and the two runs continue on the same tape. A halt returns the full tape and a fault returns the original error. The same argument transfers prior reference-machine simulation and the empty-production failure case.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick.circuitRun_eq_run`
- Truth anchor: `D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick.circuitTick_eq_tick`
- Dependency: [D5/S0/Computability/WordNetwork/TerminalOnlyObstruction](../../../../S0/Computability/WordNetwork/TerminalOnlyObstruction.md)
- Dependency: [D5/S3/Quantum/Algebra/AffineWalsh/OneExchangeController](OneExchangeController.md)
