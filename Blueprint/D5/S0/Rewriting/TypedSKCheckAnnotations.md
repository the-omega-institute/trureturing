# Constructing annotated K and S types

## Abstract

The original annotation routes copy the annotated types and form the internal K and S types.

**Theorem 1.1 (K annotations).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckAnnotations.k_walk`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckAnnotations.k_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The successful K route leaves the internal prefix of its result type above the unchanged type stack, within the K bound.

**Theorem 1.2 (S annotations).**

Lean statement: `D5/S0/Rewriting/TypedSKCheckAnnotations.s_walk`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCheckAnnotations.s_walk` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The successful S route leaves the internal prefix of its result type above the unchanged type stack, within the S bound.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKCheckAnnotations.k_walk`
- Truth anchor: `D5/S0/Rewriting/TypedSKCheckAnnotations.s_walk`
- Dependency: [D5/S0/Rewriting/TypedSKCheckRouting](TypedSKCheckRouting.md)
