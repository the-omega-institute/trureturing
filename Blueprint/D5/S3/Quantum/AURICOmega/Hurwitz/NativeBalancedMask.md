# Native quaternion half-turns

## Abstract

Two literal Hurwitz gates implement each signed coordinate half-turn.

**Theorem 1.1 (Two-letter realization on rational quaternions).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.action_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.action_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the existing gate numbering the chronological first and second gate pairs are (27, 18), (45, 9), and (54, 36) for the i, j, and k axes. On both sides the rotor product is the corresponding coordinate unit, so the composite acts by its conjugation on every input.

**Theorem 1.2 (A common probe separates every single letter).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.action_probe_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.action_probe_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the rational quaternion 1 + 2i + 3j + 4k, every single literal gate has a different signed output from each coordinate half-turn.

**Theorem 1.3 (The scalar-line reflection exchanges multiplication sides).**

Lean statement: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.reflect_left`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.reflect_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed scalar-line reflection is minus quaternion conjugation. Composing it on both sides of left multiplication gives right multiplication by the conjugate multiplier.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.action_pair`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.action_probe_ne`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Hurwitz/NativeBalancedMask.reflect_left`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](../HurwitzGateRelation.md)
