# Length and value frames for raw bits, fuel and complete run results

## Abstract

Length and value frames for raw bits, fuel and complete run results

The first bit is least significant. A word of length n is represented by the pair of n and its binary value. The partial inverse checks that the value is smaller than two to the power n and reads exactly n bits.

**Theorem 1.1 (Read back a bit frame).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.bitDecode_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.bitDecode_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every number and bitstring, decoding gives that bitstring exactly when the number is its length and value code.

**Theorem 1.2 (Read back an input and fuel).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.unpackInput_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.unpackInput_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every number and bitstring with a natural fuel, decoding gives that pair exactly when the number is its input code. Zero fuel is included.

**Theorem 1.3 (Read back a complete run result).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.unpackRun_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.unpackRun_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every number and run result, decoding gives that result exactly when the number is its run code. Fuel exhaustion, state faults, symbol faults and unreadable tapes have separate tags. Both decisions retain every payload bit.

**Theorem 1.4 (Bit frames are injective).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.bitCode_injective`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.bitCode_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct finite bitstrings have distinct length and value codes.

**Theorem 1.5 (Run frames are injective).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.packRun_injective`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.packRun_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct read results have distinct codes, including decisions with distinct payloads.

**Theorem 1.6 (Bound the two input pairings).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.packInput_bound`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.packInput_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The binary value is less than two to the power of the original width. Each pairing is smaller than the square of one plus its larger coordinate.

**Theorem 1.7 (Pack and unpack inputs by primitive recursion).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.input_codec_primrec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.input_codec_primrec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encoding folds over the raw bits. Decoding reads one digit per step for the declared width, subject to the canonical value check.

**Theorem 1.8 (Pack the numeric fields of a run result).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.packRunFrame_primrec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.packRunFrame_primrec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pair the result tag with the length and value code of the returned word. The pairing and the fold over the bits are primitive recursive.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.bitCode_injective`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.bitDecode_exact`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.input_codec_primrec`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.packInput_bound`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.packRunFrame_primrec`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.packRun_injective`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.unpackInput_exact`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.unpackRun_exact`
- Dependency: [D5/S0/Rewriting/TypedSKProofAcceptance](TypedSKProofAcceptance.md)
