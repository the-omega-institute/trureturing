# Binary framing and stack checking for annotated SK

## Abstract

Binary framing and stack checking for annotated SK

Each postfix token begins with three bits. A natural name or index uses a run of ones followed by a zero, so an index can exceed one machine word. The decoder requires exactly a context and a term on its final syntax stack.

**Theorem 1.1 (Read back the entire input).**

Lean statement: `D5/S0/Rewriting/TypedSKCodec.decodeInput_encodeInput`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCodec.decodeInput_encodeInput` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite context and annotated term, reading the encoding returns the original context and term. The input carries syntax, including all type annotations.

**Theorem 1.2 (Account for one consumed token).**

Lean statement: `D5/S0/Rewriting/TypedSKCodec.build_sound`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCodec.build_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A successful syntax-stack step adds exactly the consumed token to the stack serialization, in bottom-to-top order. The physical framing proof uses this same constructor step and serialization.

**Theorem 1.3 (A successful parse consumes the encoding).**

Lean statement: `D5/S0/Rewriting/TypedSKCodec.decodeInput_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCodec.decodeInput_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Whenever the parser returns a context and term, the whole input equals the encoding of those two objects. The token scan and the syntax stack both preserve the input prefix that has been consumed.

**Theorem 1.4 (Check a term with a stack).**

Lean statement: `D5/S0/Rewriting/TypedSKCodec.check_eq_infer`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCodec.check_eq_infer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The instruction list checks variable positions, pushes the declared combinator types and compares the argument type with the function domain. Execution consumes one instruction at each stage and has the same result as recursive inference.

**Theorem 1.5 (Check an encoded term).**

Lean statement: `D5/S0/Rewriting/TypedSKCodec.checkInput_encodeInput`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCodec.checkInput_encodeInput` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On every encoded context and term, the checker returns the inferred type or rejects the term. The encoded closed identity at the first atomic type evaluates to an accepted arrow type. The checker theorem and the equivalence with declarative typing give the corresponding typing judgment.

**Theorem 1.6 (Read back the result).**

Lean statement: `D5/S0/Rewriting/TypedSKCodec.decodeResult_encodeResult`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCodec.decodeResult_encodeResult` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The result codec has distinct representations for malformed syntax, rejected terms and a type payload. The result decoder only parses the payload.

**Theorem 1.7 (Successful result parsing is exact).**

Lean statement: `D5/S0/Rewriting/TypedSKCodec.decodeResult_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCodec.decodeResult_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Returning a result requires the complete matching status code and payload.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKCodec.build_sound`
- Truth anchor: `D5/S0/Rewriting/TypedSKCodec.checkInput_encodeInput`
- Truth anchor: `D5/S0/Rewriting/TypedSKCodec.check_eq_infer`
- Truth anchor: `D5/S0/Rewriting/TypedSKCodec.decodeInput_encodeInput`
- Truth anchor: `D5/S0/Rewriting/TypedSKCodec.decodeInput_exact`
- Truth anchor: `D5/S0/Rewriting/TypedSKCodec.decodeResult_encodeResult`
- Truth anchor: `D5/S0/Rewriting/TypedSKCodec.decodeResult_exact`
- Dependency: [D5/S0/Rewriting/TypedSK](TypedSK.md)
