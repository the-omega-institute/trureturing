# State capacity of the compiled stack controller

## Abstract

The existing stack compiler's concrete state budget for a word-network checker.

**Theorem 1.1 (Finite operation encoding).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.op_eq_of_compiled_eq`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.op_eq_of_compiled_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite-label operation encoding is injective.

**Theorem 1.2 (Run the literal stack table).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.asProgram_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.asProgram_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reading the same table as a stack program preserves the bounded run from every register frame.

**Theorem 1.3 (Count the complete finite table).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.targetStateCount`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.targetStateCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For Q source control labels and k additional registers, the compiler has Q(3k + 38) + k + 13 target states. The count includes initialization, the controller's finish labels and the padding from the product encodings. It is a count of actual finite state indices in the compiled program.

**Theorem 1.4 (Fit the word-network state domain).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.fitsStateWord`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.fitsStateWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A compiled controller fits the word-network state word exactly when its source state and register counts satisfy this inequality. The calculation concerns control. The tape may grow with the input.

**Theorem 1.5 (Transfer a successful stack execution).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.run_word_network`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.run_word_network` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual compiled word program halts with the same decision, and its decoded tape has the original output register as its bit prefix. The stack compiler bounds the target time. Each logical target tick adds at most two explicit tape words, giving a bound from the input length and the target time.

**Theorem 1.6 (Count the states of the framing pass).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_state_count`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_state_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The framing pass reads the original three-bit headers and unary payloads using a stack of frame kinds. It has 37 source labels and one extra register, which compile to 1531 target states. Type values and their equality checks require separate instructions.

**Theorem 1.7 (Bound the time of the framing pass).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_total`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_total` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each continuing instruction consumes an input bit or decreases a fixed rank of its control label. The rank is at most fourteen. Sixteen times the remaining bit count plus the rank decreases at every continuing instruction. Its initial value is sixteen times the input bit count plus six, so sixteen times that count plus eight suffices.

**Theorem 1.8 (Run the framing pass on the word tape).**

Lean statement: `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_word_halt`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_word_halt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both complete and incomplete syntax bring the compiled word program to a real halt. The state, time and tape bounds use the finite table of the framing pass.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.asProgram_run`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.fitsStateWord`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.op_eq_of_compiled_eq`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.run_word_network`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_state_count`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_total`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.syntaxFrameMachine_word_halt`
- Truth anchor: `D5/S0/Rewriting/TypedSKStackCompile.targetStateCount`
- Dependency: [D5/S0/Computability/BinaryMachine/StackCompile](../Computability/BinaryMachine/StackCompile.md)
- Dependency: [D5/S0/Computability/BinaryMachine/StackFrame](../Computability/BinaryMachine/StackFrame.md)
- Dependency: [D5/S0/Computability/BinaryMachine/StackWords](../Computability/BinaryMachine/StackWords.md)
- Dependency: [D5/S0/Computability/WordNetwork/Simulation](../Computability/WordNetwork/Simulation.md)
- Dependency: [D5/S0/Rewriting/TypedSK](TypedSK.md)
- Dependency: [D5/S0/Rewriting/TypedSKCodec](TypedSKCodec.md)
- Dependency: [D5/S0/Rewriting/TypedSKStackFrames](TypedSKStackFrames.md)
- Dependency: [D5/S0/Rewriting/TypedSKStackStorage](TypedSKStackStorage.md)
- Dependency: [D5/S0/Rewriting/TypedSKStackTypeOperations](TypedSKStackTypeOperations.md)
