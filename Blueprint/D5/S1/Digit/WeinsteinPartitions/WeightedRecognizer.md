# Weighted Berstel Recognizer

## Abstract

The weighted Berstel recognizer balances accepted input counts by the number of ones modulo three.

**Definition 1.1 (Four states).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.State`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.State` (`✓ std3`).

*Citation.* Jeffrey Shallit (2021). *Robbins and Ardila meet Berstel*. DOI: [10.1016/j.ipl.2020.106081](https://doi.org/10.1016/j.ipl.2020.106081). URL: <https://arxiv.org/abs/2007.14930v2>.

*Commentary.*

The states A, B, C, and D are those of Berstel's DFA as reproduced in Shallit's Figure 1. Its initial state is A and its accepting states are A and D.

**Definition 1.2 (Transitions on a bit pair).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.step`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.step` (`✓ std3`).

*Citation.* Jeffrey Shallit (2021). *Robbins and Ardila meet Berstel*. DOI: [10.1016/j.ipl.2020.106081](https://doi.org/10.1016/j.ipl.2020.106081). URL: <https://arxiv.org/abs/2007.14930v2>.

*Commentary.*

The first bit is from the input and the second from the target. From A, 00 stays at A, 01 goes to B, and 11 goes to D. From B, 10 goes to C. From C, 00 and 11 go to B, and 10 goes to A. From D, 00 goes to A. Every other pair is rejected by returning none.

**Definition 1.3 (Acceptance from a given state).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.AcceptsFrom`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.AcceptsFrom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Starting at the given state, read the two words from left to right in lockstep. Acceptance requires every transition to succeed and both words to end together at A or D. Two empty words are accepted exactly from A and D.

**Definition 1.4 (Shifted Fibonacci value).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.value`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.value` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value of a Boolean word is the sum of the Fibonacci weights at its ones. The natural shift sets the last bit's weight to Nat.fib (shift + 2), and each position to the left raises the index by one. The empty word has value zero.

**Definition 1.5 (Canonical target words).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.Canonical`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.Canonical` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A Boolean word is canonical when each adjacent pair contains a zero. This includes the empty word, single bits, and words padded with leading zeros.

**Theorem 1.6 (Recognition of equal values).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.accepts_iff_value_eq`

*Proof.* Machine-checked in Lean as `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.accepts_iff_value_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every natural shift, for equal-length input and canonical target words, acceptance from A is equivalent to equality of their shifted Fibonacci values. The proof tracks the integer difference between the input and target prefix sums in consecutive Fibonacci weights. Bounds on the remaining suffixes rule out equality after a rejected transition.

**Definition 1.7 (Input enumeration).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a target word and a Boolean seed, enumerate the input words by following both possible input bits at each target bit, from most to least significant. The seed chooses A when false and B when true. The list appends the inputs ending at D to those ending at A.

**Theorem 1.8 (Membership and acceptance).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.mem_acceptedInputs_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.mem_acceptedInputs_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any target, seed, and input, the input belongs to the enumeration exactly when it is accepted from the state selected by the seed. The target may be any Boolean word.

**Theorem 1.9 (Uniqueness of entries).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs_nodup`

*Proof.* Machine-checked in Lean as `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs_nodup` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any target and either seed, the enumeration has no duplicate entries. Each input prefix has at most one state for a fixed target prefix, and extending an input by a bit preserves the prefix and records the new bit.

**Definition 1.10 (Counts of words by residue).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.residueCount`

*Formalization.* `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.residueCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For any list of Boolean words and any natural residue, count the list entries whose number of ones has that remainder modulo three. Repeated entries are counted with their list multiplicity.

**Theorem 1.11 (Balance for both seeds).**

Lean statement: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs_residueCounts_balanced`

*Proof.* Machine-checked in Lean as `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs_residueCounts_balanced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every Boolean target word and either seed, the counts at residues zero, one, and two for the accepted input list have all three pairwise absolute differences at most one, and at least two counts are equal. The differences are taken in the integers. Shallit uses Berstel's automaton and a finite computation to bound differences for unrestricted Fibonacci partitions. Here each input one contributes a factor of t in the integer polynomial quotient by t² + t + 1. The accepting weight sums the entries for A and D, with coefficients r₀ − r₂ and r₁ − r₂ for the three counts. The 61-row table contains both unit seeds, is closed under either target bit, and restricts the accepting weight in every row to zero or one of ±1, ±t, ±t². Closure gives the bound for words of arbitrary length.

## References

- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.AcceptsFrom`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.Canonical`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.State`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs_nodup`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.acceptedInputs_residueCounts_balanced`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.accepts_iff_value_eq`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.mem_acceptedInputs_iff`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.residueCount`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.step`
- Truth anchor: `D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.value`
