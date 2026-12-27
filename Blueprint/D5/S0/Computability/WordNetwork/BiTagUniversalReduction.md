# An effective reduction to the admitted bi-tag source

## Abstract

One fixed effective bi-tag source preserves the exact output of the numerical universal interpreter.

The original numerical code and its argument fix the input. The executable bounded interpreter and finite production table are fixed. The translation is the clockwise encoding of that table and the numbered initial ring. Apply the source adapter's admitted-input result to these exact operands. There are at least two tags and a nonempty list of letters after the tag. The restricted loader returns exactly the configuration returned by the original loader. Its initial right tape decodes to an empty before-tag list, the initial ring's tag, and all its letters in order.

**Theorem 1.1 (The actual source returns exactly the original value).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every program, argument and number, the number is a partial result exactly when there is a source fuel budget and a returned tape that decodes to that number. The decoder reads the inclusive right side of the halted tape.

**Theorem 1.2 (Termination in either model).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_terminates_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_terminates_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every program and argument, the partial result is defined exactly when the actual source execution returns a complete tape at some fuel budget.

**Theorem 1.3 (Every raw terminal word has a numerical result).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_halt_yields_value`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_halt_yields_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a program, argument, fuel and raw terminal word returned at that fuel. At the same fuel, executing and decoding the source observation returns a complete tape, and the inclusive right side of this tape decodes to a number.

**Theorem 1.4 (Counted execution gives a source budget).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_budget`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a numbered native halt after steps moves and writes, let cells count the left list, head and right list of the initial numbered tape. Set turns to steps * (2 * (cells + steps + 2) + 1) + 1. There is a bi-tag fuel budget at most turns * (cells + turns + 4) + 1 for which the source returns exactly the native output tape.

**Theorem 1.5 (A bounded replay for every produced value).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_within_budget`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_within_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every number returned by the original partial program, there are a counted native halt, a tape and a source fuel budget. With cells and turns as above for that counted halt, the source fuel is at most turns * (cells + turns + 4) + 1. Both runs return that tape, whose numerical readout is the given result.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_budget`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_halt_yields_value`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_terminates_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_within_budget`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagConcreteEvaln](BiTagConcreteEvaln.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagSourceAdapter](BiTagSourceAdapter.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalClosure](BiTagUniversalClosure.md)
