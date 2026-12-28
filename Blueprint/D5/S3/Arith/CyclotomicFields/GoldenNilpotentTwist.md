# Exact finite nilpotent twist pairing and clipped length arithmetic

## Abstract

GoldenNilpotentTwist

**Theorem 1.1 (Anti-diagonal coordinate extraction).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_coordinate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_coordinate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pairing a finite vector with the reverse-coordinate unit vector gives the selected coordinate exactly.

**Theorem 1.2 (Anti-diagonal pairing separates vectors).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_separates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_separates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vector pairing to zero with every finite test vector is itself zero.

**Theorem 1.3 (Annihilator and orthogonal ideal equivalence).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.annihilator_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.annihilator_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the stated separating multiplication-balanced pairing, annihilation of an ideal is equivalent to vanishing of all pairings with that ideal.

**Theorem 1.4 (Exact finite nilpotent shift).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.nilpotent_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.nilpotent_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the two elements have respective vanishing powers, their sum has vanishing power at the indicated combined threshold.

**Theorem 1.5 (Depth-one scalar length).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_scalar`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With positive coefficient precision, ramification degree and finite quotient length, clipping additionally at one gives exactly length one.

**Theorem 1.6 (Exact nilpotent rank saturation).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.jordan_saturation`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.jordan_saturation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At coefficient precision one and quotient length at least the ramification degree, the clipped observation length is the minimum of rank and ramification degree.

**Theorem 1.7 (Exact clipped balanced filtration layer).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_balanced_layer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_balanced_layer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The stated clipped finite length has the exact three-case filtration layer formula determined by its quotient and remainder.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.annihilator_orthogonal`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_balanced_layer`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.clipped_scalar`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.jordan_saturation`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.nilpotent_shift`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_coordinate`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenNilpotentTwist.pairing_separates`
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower](GoldenEisensteinTower.md)
