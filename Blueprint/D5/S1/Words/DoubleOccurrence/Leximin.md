# First-Occurrence Labels

## Abstract

First-occurrence labels give the canonical representatives of the contraction data.

**Definition 1.1 (Lexicographically least labels).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Leximin.Leximin`

*Formalization.* `D5/S1/Words/DoubleOccurrence/Leximin.Leximin` (`✓ std3`).

*Citation.* Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu (2026). *Pattern Recurrence Indices of Double Occurrence Words*. URL: <https://arxiv.org/abs/2612.00880v1>.

*Commentary.*

Give the first distinct letter label 1 and each new letter the next positive label. At its first occurrence, any other permissible label is larger. Hence these lists are the lexicographically least representatives of the classes under relabeling.

**Theorem 1.2 (Uniqueness of the maximal expansion).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Leximin.word_injective_of_maximal`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Leximin.word_injective_of_maximal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal expanded words give equal maximal templates, with the same pairing, lengths and orientations.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/Leximin.Leximin`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/Leximin.word_injective_of_maximal`
- Dependency: [D5/S1/Words/DoubleOccurrence/ExpansionLayout](ExpansionLayout.md)
