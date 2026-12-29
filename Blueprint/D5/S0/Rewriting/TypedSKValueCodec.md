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

The decoder laws imply injectivity. Equal codes decode to equal bitstrings or equal complete run results, including their decision and every payload bit.

For any bitstring b and natural fuel f, let w be its length, v = bitsValue(b), and c = bitCode(b). Then v < 2^w, c < (max(w, v) + 1)^2, and packInput((b, f)) < (max(c, f) + 1)^2. In WordArithmetic, fixedBits_bitsValue and bitsValue_fixedBits give v = v mod 2^w. Since 2^w is positive, Nat.mod_lt gives the first bound. The pinned Mathlib lemma Nat.pair_lt_max_add_one_sq applied to (w, v) and (c, f) gives the other two.

**Theorem 1.4 (Pack and unpack inputs by primitive recursion).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.input_codec_primrec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.input_codec_primrec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Encoding folds over the raw bits. Decoding reads one digit per step for the declared width, subject to the canonical value check.

**Theorem 1.5 (Pack the numeric fields of a run result).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.packRunFrame_primrec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.packRunFrame_primrec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pair the result tag with the length and value code of the returned word. The pairing and the fold over the bits are primitive recursive.

**Theorem 1.6 (Pack and unpack complete run results by primitive recursion).**

Lean statement: `D5/S0/Rewriting/TypedSKValueCodec.run_codec_primrec`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKValueCodec.run_codec_primrec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source result is equivalent to a choice between four errors and a decision with its full bitstring. Both directions use the same numeric frames. Decoding rejects unknown tags, nonempty error payloads and noncanonical bit frames.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.bitDecode_exact`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.input_codec_primrec`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.packRunFrame_primrec`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.run_codec_primrec`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.unpackInput_exact`
- Truth anchor: `D5/S0/Rewriting/TypedSKValueCodec.unpackRun_exact`
- Dependency: [D5/S0/Rewriting/TypedSKProofAcceptance](TypedSKProofAcceptance.md)
