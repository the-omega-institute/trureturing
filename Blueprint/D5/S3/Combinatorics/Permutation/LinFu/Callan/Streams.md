# Legal expansion words

## Abstract

Legal root and slot words encode increasing ordered trees.

**Definition 1.1 (Legal expansion words).**

Lean statement: `D5/S3/Combinatorics/Permutation/LinFu/Callan/Streams.Legal`

*Formalization.* `D5/S3/Combinatorics/Permutation/LinFu/Callan/Streams.Legal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An operation replaces one active slot by its ordered children. The chosen slot lies between one and the current width, and a leaf operation uses the first slot. A legal word starts with the root degree and ends with width zero. At an internal operation the slack is the current width minus the chosen slot.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/LinFu/Callan/Streams.Legal`
