# Simulating the native tape by a finite ring

## Abstract

Explicit finite tables for clockwise simulation of TM0 tape operations.

Represent the head and both blank-extended sides separately, with each side beginning at the nearest neighbor. Encode this tape on an oriented ring, with boundary markers that allow either side to grow when the head moves into an implicit blank. A synchronized ring carries the native control label.

**Theorem 1.1 (Resume after one native instruction).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.resume_step_budget`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Ring.resume_step_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any native transition that writes or moves, a positive number of ring turns resumes at the next label with the exact tape update. The bound is twice the sum of both side lengths and three, plus one. An empty side supplies a new blank when the head moves into it, so the bound includes both directions of tape growth.

**Theorem 1.2 (The terminal ring determines the complete tape).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.decode_halt`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Ring.decode_halt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The decoder recovers the head and the two finite side lists from the emitted terminal ring. In particular, two terminal rings coincide only when these complete tape representatives coincide.

**Theorem 1.3 (Read a returned table execution).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halt_output`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halt_output` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite numbered source, starting label, tape and fuel, a returned clockwise configuration determines a native halted tape. Decoding that configuration gives the same tape.

**Theorem 1.4 (The complete tape at termination).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halts_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halts_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A native halt with a given final tape is equivalent to the existence of a finite clockwise run whose terminal configuration decodes to that tape. The equivalence quantifies the whole finite tape representative, including its head.

**Theorem 1.5 (A bound for the clockwise execution).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halt_budget`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halt_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a native halting trace of length steps and a starting tape with cells explicit positions, multiply steps by one plus twice the sum of cells, steps and two, then add one to obtain turns. There is a returning clockwise execution with fuel at most turns times (cells plus turns plus four), plus one. Its decoded tape is the given native output.

**Theorem 1.6 (Recover the original partial tape evaluation).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.source_eval_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagTM0Ring.source_eval_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a numbered machine started at its default label on the numbered input, membership of the inclusive right tape in its native partial evaluation is equivalent to a finite source run followed by terminal-word and ring decoding, with the required right tape. The source step must satisfy the rules of the compiled clockwise table. The right tape includes the head and is interpreted with trailing blank equivalence.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.decode_halt`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.resume_step_budget`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.source_eval_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halt_budget`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halt_output`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagTM0Ring.table_halts_iff`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagClockwise](BiTagClockwise.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagTM0Tape](BiTagTM0Tape.md)
