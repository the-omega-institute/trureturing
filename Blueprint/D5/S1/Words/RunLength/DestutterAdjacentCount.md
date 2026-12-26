# Adjacent changes and destuttered length

## Abstract

A compressed word has one letter for each constant run.

**Theorem 1.1 (Count the changes between neighboring letters).**

Lean statement: `D5/S1/Words/RunLength/DestutterAdjacentCount.length_destutter_eq_countP_adjacent_ne`

*Proof.* Machine-checked in Lean as `D5/S1/Words/RunLength/DestutterAdjacentCount.length_destutter_eq_countP_adjacent_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite word over a type with decidable equality, zip the word with its tail and count the pairs with unequal letters. The destuttered word has that many letters, plus one if the original word is nonempty.

An equal adjacent pair adds no letter. An unequal adjacent pair starts another run. The empty word has no initial letter, and a one-letter word has no adjacent pair.

## References

- Truth anchor: `D5/S1/Words/RunLength/DestutterAdjacentCount.length_destutter_eq_countP_adjacent_ne`
