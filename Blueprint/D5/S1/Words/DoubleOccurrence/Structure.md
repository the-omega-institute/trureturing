# Repeat and Return Reductions

## Abstract

Repeat and return reductions and the mate involution of a double occurrence word.

**Definition 1.1 (Double occurrence).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Structure.OccursTwice`

*Formalization.* `D5/S1/Words/DoubleOccurrence/Structure.OccursTwice` (`✓ std3`).

*Citation.* Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu (2026). *Pattern Recurrence Indices of Double Occurrence Words*. URL: <https://arxiv.org/abs/2612.00880v1>.

*Commentary.*

Every letter that occurs in the word occurs exactly twice.

**Definition 1.2 (One reduction).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Structure.Reduces`

*Formalization.* `D5/S1/Words/DoubleOccurrence/Structure.Reduces` (`✓ std3`).

*Citation.* Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu (2026). *Pattern Recurrence Indices of Double Occurrence Words*. URL: <https://arxiv.org/abs/2612.00880v1>.

*Commentary.*

Factor the list as u, first, v, second, z. The first block is nonempty. The second block equals the first block or its reversal. The three surviving lists concatenate in their original order.

**Definition 1.3 (Pattern recurrence index exactly two).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Structure.IndexTwo`

*Formalization.* `D5/S1/Words/DoubleOccurrence/Structure.IndexTwo` (`✓ std3`).

*Citation.* Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu (2026). *Pattern Recurrence Indices of Double Occurrence Words*. URL: <https://arxiv.org/abs/2612.00880v1>.

*Commentary.*

A two-step sequence reaches the empty word, and a one-step sequence cannot. Two steps also imply the initial word is nonempty, which excludes index zero.

**Theorem 1.4 (A reduction to the empty word).**

Lean statement: `D5/S1/Words/DoubleOccurrence/Structure.reduces_nil_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/Structure.reduces_nil_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A list reduces to empty in one step exactly when it is an entire repeat or return.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/Structure.IndexTwo`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/Structure.OccursTwice`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/Structure.Reduces`
- Truth anchor: `D5/S1/Words/DoubleOccurrence/Structure.reduces_nil_iff`
