# Syntax preflight

## Abstract

The finite framing pass recognizes the annotated SK codec and preserves the original input for checking.

**Theorem 1.1 (Every encoded syntax tree is accepted).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_encoding`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_encoding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The framing machine accepts the complete context and term encoding in finite fuel, with both framing registers empty.

**Theorem 1.2 (An accepting unary header has a terminator).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_unary_header`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_unary_header` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An accepting run from an atom or variable header has consumed a unary name followed by zero. The remaining run accepts with the corresponding completed frame, and the consumed fuel is the name plus six.

**Theorem 1.3 (An accepting nonempty prefix contains a packet).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_packet`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_packet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Acceptance implies that the pending input is empty or begins with one complete token packet, including its required unary terminator where applicable.

**Theorem 1.4 (Acceptance is equivalent to codec success).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_iff_decode`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_iff_decode` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The physical framing machine accepts within some finite fuel exactly when the original codec decodes the complete input to a context and term.

**Theorem 1.5 (A malformed input reaches a rejecting halt).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_rejects_malformed`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.framing_rejects_malformed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the decoder returns none, the framing run with sixteen times the input bit length plus eight fuel halts with decision false.

**Theorem 1.6 (Every input reaches its exact preflight decision).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_run`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_run` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Within twenty-one times the input bit length plus fourteen stack instructions, preflight halts with the complete input in register zero and accepts exactly when the codec decodes it.

**Theorem 1.7 (A valid encoding is ready for the checker).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_accepts_and_clears`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_accepts_and_clears` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A complete encoding reaches an accepting halt within the same bound, preserving the original input and clearing the two grammar registers.

**Theorem 1.8 (The ordinary word-network execution preserves the grammar decision).**

Lean statement: `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_word_halt`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_word_halt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ordinary compiled controller uses 2171 states including initialization. The word-network run halts within the compiler budget, retains the input on the decoded tape, has encoded tape size at most the input length plus twice the number of steps, and accepts exactly on decoder success.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_encoding`
- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_iff_decode`
- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_packet`
- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_accepts_unary_header`
- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.framing_rejects_malformed`
- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_accepts_and_clears`
- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_run`
- Truth anchor: `D5/S0/Rewriting/TypedSKSyntaxInput.preflight_word_halt`
- Dependency: [D5/S0/Rewriting/TypedSKCodec](TypedSKCodec.md)
- Dependency: [D5/S0/Rewriting/TypedSKStackCompile](TypedSKStackCompile.md)
