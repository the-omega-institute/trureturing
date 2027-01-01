# Exact input for finite typed SK proof search

## Abstract

Exact input for finite typed SK proof search

A request carries one formula and a finite ordered list of assumptions. The goal precedes the assumptions. Each formula uses the existing tagged type payload. A one precedes each payload bit and a zero ends the field. The length and value code preserves the entire bitstring.

**Theorem 1.1 (Read the original ordered proof-search request).**

Lean statement: `D5/S0/Rewriting/TypedSKGoalCodec.decode_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKGoalCodec.decode_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every number, ordered type context and goal type, decoding the number yields exactly that context and goal if and only if the number is the encoding of that context and goal. This includes empty contexts and repeated assumptions. The decoder consumes every field, including the last field's terminating bit.

This describes the input data of a proof search. The result gives a unique interpretation of a successful parse. Running the search and checking certificates require their own execution results.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKGoalCodec.decode_exact`
- Dependency: [D5/S0/Rewriting/TypedSKValueCodec](TypedSKValueCodec.md)
