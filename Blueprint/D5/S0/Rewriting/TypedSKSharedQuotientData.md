# Shared control quotient data

## Abstract

Packed class and representative pages for the checked shared SK control quotient.

**Definition 1.1 (Class pages by original control ID).**

Lean statement: `D5/S0/Rewriting/TypedSKSharedQuotientData.classPage`

*Formalization.* `D5/S0/Rewriting/TypedSKSharedQuotientData.classPage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each page packs up to 128 class entries in 12-bit slots, starting at the least significant end. The value 4095 marks an absent state.

**Definition 1.2 (Representative pages by class ID).**

Lean statement: `D5/S0/Rewriting/TypedSKSharedQuotientData.repPage`

*Formalization.* `D5/S0/Rewriting/TypedSKSharedQuotientData.repPage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each page packs up to 128 original control IDs in 16-bit slots. The shared loop checks the representatives against the original controller before it uses the quotient.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKSharedQuotientData.classPage`
- Truth anchor: `D5/S0/Rewriting/TypedSKSharedQuotientData.repPage`
