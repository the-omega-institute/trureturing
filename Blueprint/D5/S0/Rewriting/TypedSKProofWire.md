# Request binding for a typed SK proof certificate

## Abstract

Request binding for a typed SK proof certificate

The outer pair carries a complete numerical request and a tagged payload. Tag zero selects the positive branch. The payload contains the annotated term, the proposed normal form, the checking fuel and the evaluation fuel. Each term uses an empty-context syntax frame. The original context comes from the request and supplies the meaning of every index.

**Theorem 1.1 (Recover all fields for the same request).**

Lean statement: `D5/S0/Rewriting/TypedSKProofWire.decode_exact`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofWire.decode_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every ordered context, goal, number, annotated term and evidence, decoding the number for that request gives the term and evidence exactly when the number is their positive encoding for that request. Both fuel values and the normal form are preserved.

The decoder checks the request and the syntax of the evidence. Acceptance still requires replay of both original programs.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKProofWire.decode_exact`
- Dependency: [D5/S0/Rewriting/TypedSKGoalCodec](TypedSKGoalCodec.md)
