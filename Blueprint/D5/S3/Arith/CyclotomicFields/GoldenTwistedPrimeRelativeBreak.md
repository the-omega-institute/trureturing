# Twisted prime-relative break arithmetic

## Abstract

GoldenTwistedPrimeRelativeBreak

**Theorem 1.1 (Unique constant-block grade).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.block_constant_grade`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.block_constant_grade` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the explicit coefficient valuation bounds, the constant slot uniquely attains its grade, directly using protected Eisenstein grade separation. The valuation bounds from local norm-block fields remain written.

**Theorem 1.2 (Exceptional first inverse-Herbrand increment).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.exceptional_first_increment`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.exceptional_first_increment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Specializing the protected relative radical jump formula yields the exact rational increment 2p minus 1. This is the finite arithmetic of the inverse-Herbrand piece, not a local-field ramification formalization.

**Theorem 1.3 (First contact forced by the supplied absolute-break conditions).**

Lean statement: `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.absolute_break_forces_first_contact`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.absolute_break_forces_first_contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the explicit first inverse-Herbrand pieces, a break at most p and not p minus 1, and the contact lower bound p to the r, the arithmetic forces r equal to one, initial break p and relative distance 2p. The identification of these hypotheses with an actual conditional golden field, the normal closure, absolute Galois group and its filtration remain written. No converse or actual exceptional-prime occurrence is claimed.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.absolute_break_forces_first_contact`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.block_constant_grade`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/GoldenTwistedPrimeRelativeBreak.exceptional_first_increment`
- Dependency: [D5/S3/Arith/CyclotomicFields/GoldenEisensteinTower](GoldenEisensteinTower.md)
- Dependency: [D5/S3/Arith/CyclotomicFields/PrimaryGoldenRamification](PrimaryGoldenRamification.md)
