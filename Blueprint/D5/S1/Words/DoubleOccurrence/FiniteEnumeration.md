# Enumerating the Typed Mate Maps

## Abstract

Recursive typed mate enumeration is exhaustive and has no duplicates.

**Theorem 1.1 (The enumeration is complete).**

Lean statement: `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.mem_enumerate`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.mem_enumerate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pair the first slot with each possible partner. Choose singleton, long repeat or long return, then continue with the remaining slots in order.

**Theorem 1.2 (The enumeration has no duplicates).**

Lean statement: `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.enumerate_nodup`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.enumerate_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The partner and type at the first slot determine the first branch, and the restriction to the complement determines the recursive choice.

**Theorem 1.3 (The finite predicate agrees with the boundary test).**

Lean statement: `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.accepted_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.accepted_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The executable test counts joined boundaries directly after removing a pair and keeping the order of the other slots.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.accepted_iff`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.enumerate_nodup`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/FiniteEnumeration.mem_enumerate`
- Dependency: [D5/S1/Words/DoubleOccurrence/TemplateCriterion](TemplateCriterion.md)
