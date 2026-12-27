# An effective reduction to the admitted bi-tag source

## Abstract

One fixed effective bi-tag source preserves the exact output of the numerical universal interpreter.

The original numerical code and its argument fix the input. The explicit bounded interpreter and its finite production table are the same for all queries.

**Theorem 1.1 (The translated input is admitted).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.translate_admitted`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.translate_admitted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are at least two tags and a nonempty word. The initial right tape decodes to the original tag and ring.

**Theorem 1.2 (The actual source returns exactly the original value).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The output comes from the inclusive right side of the halted tape. Each partial result has a terminating source run, and every decoded numerical result is a partial result.

**Theorem 1.3 (Termination in either model).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_terminates_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_terminates_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A numerical query has a defined value exactly when the actual source exposes a complete terminating tape.

**Theorem 1.4 (Every raw terminal word has a numerical result).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_halt_yields_value`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_halt_yields_value` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The original execution produces a numbered native stopping tape. Its inclusive right side carries the independently established partial result.

**Theorem 1.5 (Counted execution gives a source budget).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_budget`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound is computed from the explicit starting tape length and the counted native instructions, including the final source observation.

**Theorem 1.6 (A bounded replay for every produced value).**

Lean statement: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_within_budget`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_within_budget` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A terminating original calculation has a counted native trace, a finite source budget and the exact decoder result. The displayed bounds concern the bi-tag source transitions.

## References

- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_budget`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_halt_yields_value`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_terminates_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_iff`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.source_value_within_budget`
- Truth anchor: `D5/S0/Computability/WordNetwork/BiTagUniversalReduction.translate_admitted`
- Dependency: [D5/S0/Computability/WordNetwork/BiTagConcreteEvaln](BiTagConcreteEvaln.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagSourceAdapter](BiTagSourceAdapter.md)
- Dependency: [D5/S0/Computability/WordNetwork/BiTagUniversalClosure](BiTagUniversalClosure.md)
