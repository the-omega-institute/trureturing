# Twisted shifts of finite words

## Abstract

The residue selects the source letter and the quotient counts boundary crossings.

**Definition 1.1 (Twisted shift).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift.twistedShift`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift.twistedShift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a word of positive length, move each letter one place left. Apply an arbitrary letter map to the first letter as it moves to the last position.

**Theorem 1.2 (Source position and number of crossings).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift.iterate_twistedShift_apply`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift.iterate_twistedShift_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For position i after t shifts on a word of length n, divide i plus t by n. The remainder selects the source position, and the quotient tells how many times to apply the letter map to the original letter there.

After a full lap each position has its original letter with one application of the map. Two laps return the original word when the map is an involution.

## References

- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift.iterate_twistedShift_apply`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/TwistedWordShift.twistedShift`
