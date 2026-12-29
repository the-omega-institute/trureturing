# Nearest realizations of the single-hole completions

## Abstract

A balanced hidden encoding and a two-valued initial outer table determine a nearest realization of every nonconstant single-hole completion.

**Theorem 1.1 (The nearest orientation of each nonconstant completion).**

Lean statement: `D5/S3/Observer/Separation/BooleanBlockWithheldSchedule/Completion.target_nearest`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/BooleanBlockWithheldSchedule/Completion.target_nearest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each initial hidden table uses both bits equally often, and the omitted input uses the all-true address. The displayed label is a fixed unit vector. The initial outer table is that vector off the omitted address, with one further zero address in the singleton-output case.

When the omitted label differs from the displayed label, every realizing hidden table separates the omitted coordinate value from the other values in that block. With the omitted coordinate encoded as true, this costs half the row count minus one. The other orientation costs two further hidden edits. The full product reaches every address. Moving the exceptional output from a zero address to a unit-vector address cannot reduce the outer distance by the Hamming triangle inequality. Thus the chosen orientation attains the unique nearest realization.

## References

- Truth anchor: `D5/S3/Observer/Separation/BooleanBlockWithheldSchedule/Completion.target_nearest`
- Dependency: [D5/S3/Observer/Separation/BooleanBlockTeacher](../BooleanBlockTeacher.md)
- Dependency: [D5/S3/Observer/Separation/FixedBlockSliceCapacity](../FixedBlockSliceCapacity.md)
