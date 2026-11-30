# Lexicographic powers of the six-letter standard example

## Abstract

Three finite ranks realize the lexicographic powers of the standard example.

**Definition 1.1 (Words on the standard example).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.Word`

*Formalization.* `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.Word` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A letter has an index in Fin 3 and a Boolean that is false for a lower letter and true for an upper letter. Length zero has the single empty word. At each positive length a word consists of a letter and a shorter word.

**Definition 1.2 (First differing letter).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.wordLE`

*Formalization.* `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.wordLE` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Equal words are comparable. At the first differing position, the smaller letter must be lower, the larger letter must be upper, and their indices must differ. The partial order instance uses this relation.

**Definition 1.3 (Finite rank realizers).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.HasRealizer`

*Formalization.* `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.HasRealizer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A realizer of size d is a family indexed by Fin d of injective natural-number ranks on the words. One word is below another exactly when its rank is at most the other's in every entry. An injective rank pulls back a total order, and enumerating a finite linear extension gives such a rank. The entries may repeat.

**Theorem 1.4 (Three ranks realize every word length).**

Lean statement: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.three_realizer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.three_realizer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For index i, the two other lower letters come first, followed by the upper letter at i, the lower letter at i, and the two other upper letters. Each pair of other letters is ordered cyclically starting at i plus one modulo three. The intersection of the three strict letter orders consists exactly of the lower-to-upper comparisons with distinct indices. For each order, the letter ranks are the base-six digits of the word rank, with the first letter most significant. The three word ranks therefore compare at the same first differing position. At length zero each rank is zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.HasRealizer`
- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.Word`
- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.three_realizer`
- Truth anchor: `D5/S3/Combinatorics/Poset/AtlasThickness/WordOrder.wordLE`
