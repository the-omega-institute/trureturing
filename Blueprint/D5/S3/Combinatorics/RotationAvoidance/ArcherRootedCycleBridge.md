# Rooted cycle words and circular 1432 avoidance

## Abstract

Rooting a single cycle at its minimum gives a unique word and reduces avoidance in every rotation to two ordinary pattern tests.

**Definition 1.1 (Cycle word from a chosen label).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a permutation of n labels numbered from zero, the entry at position i is the result of applying the permutation i times to the chosen starting label.

**Definition 1.2 (Single-cycle condition).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.IsSingleCycle`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.IsSingleCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For every pair of labels x and y, some iterate of x with index less than n equals y.

**Definition 1.3 (Decreasing patterns in one-line notation).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.AvoidsDecreasing`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.AvoidsDecreasing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

There is no sequence of k strictly increasing input labels whose images under the permutation are strictly decreasing.

**Definition 1.4 (Avoiding 1432 from every root).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.Avoids1432InEveryRotation`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.Avoids1432InEveryRotation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For every starting label, the cycle word has no four entries in increasing position order whose relative ranks are 1, 4, 3, 2.

**Definition 1.5 (The cyclic avoider count).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.count`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.count` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Count permutations of n labels that form a single cycle, avoid decreasing subsequences of length k in one-line notation, and avoid 1432 in every cycle form. Each permutation contributes once.

**Definition 1.6 (The proposed counting function).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.formula`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.formula` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The value is zero for k equal to zero or one. For k equal to two it is one when n equals one and zero otherwise. For k equal to three, square (n minus two), add one, divide by two rounding down, and add one. For k equal to four the value is one when n is at most two. Otherwise, multiply (n minus two) by three, add one, divide by two rounding down, and subtract that quotient from two raised to (n minus one). For k at least five, add one to two raised to n, then subtract twice n plus the number of three-element subsets of n labels. All arithmetic is on natural numbers, with subtraction truncated at zero.

**Definition 1.7 (The enumeration statement).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.enumerationStatement`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.enumerationStatement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The proposition asserts equality of the cyclic avoider count and the proposed counting function for every positive word length n and every positive decreasing-pattern length k.

**Theorem 1.8 (The entry at position zero).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a nonempty label set, the entry at position zero of the cycle word is the chosen starting label.

**Theorem 1.9 (A single cycle lists each label once).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_bijective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_bijective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The first n iterates of any starting label in a single cycle give a bijection from positions to labels. The single-cycle condition gives surjectivity between the two finite sets of the same size.

**Definition 1.10 (The cycle word as a bijection).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWordEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWordEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Package the cycle word of a single cycle from a chosen starting label as an equivalence of the position set with the label set.

**Theorem 1.11 (One step around the cycle).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Applying the single-cycle permutation to the entry at any position yields the entry at the next cyclic position, including the step from the last position back to zero.

**Theorem 1.12 (Modular form of one step).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_step_mod`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_step_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Applying the single-cycle permutation to the entry at position i gives the entry at the remainder of i plus one modulo n.

**Theorem 1.13 (Rerooting as a position shift).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

In a single cycle, start at the entry in position r of the original word. The new entry at position i is the original entry at the remainder of r plus i modulo n.

**Theorem 1.14 (Rerooting as a list rotation).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_ofFn_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_ofFn_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Listing the entries of a single cycle from the label in position r gives the original list rotated to start at position r.

**Definition 1.15 (The successor permutation of a word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A word that lists each label once determines a permutation sending each label to the next label in the word, with the final label sent to the first.

**Theorem 1.16 (The successor permutation is a single cycle).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord_isSingleCycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord_isSingleCycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Cyclic shifts of the positions connect any two labels in the word, so the successor permutation satisfies the single-cycle condition.

**Theorem 1.17 (Reading back the original word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_successorOfWord`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_successorOfWord` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

In a nonempty word that lists each label once, iterating its successor permutation from the first label recovers the original entry at every position.

**Theorem 1.18 (Recovering the original permutation).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord_cycleWordEquiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord_cycleWordEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Reading cyclic successors from the word of a single cycle recovers the original permutation for any choice of starting label.

**Definition 1.19 (The minimum-rooted word equivalence).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.singleCycleEquivRootedWord`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.singleCycleEquivRootedWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive n, single-cycle permutations correspond bijectively to words that list every label once and begin at zero. Reading from zero and taking cyclic successors give the two inverse maps.

**Theorem 1.20 (Testing rotations of one chosen word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoids1432_iff_rooted_rotations`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoids1432_iff_rooted_rotations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a single cycle and any chosen root, avoidance of 1432 from every starting label is equivalent to avoidance in every cyclic position shift of that root's word. Each starting label occurs at a position of the chosen word.

**Theorem 1.21 (Decreasing patterns as ordered successor edges).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoidsDecreasing_successorOfWord_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoidsDecreasing_successorOfWord_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The successor permutation avoids a decreasing pattern of length k exactly when no k word positions have strictly increasing source labels and strictly decreasing cyclic successor labels, in the same chosen order.

**Theorem 1.22 (The 321 and 2143 tests after the root).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoids1432_iff_minimum_rooted_avoids321_2143`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoids1432_iff_minimum_rooted_avoids321_2143` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a single cycle on a nonempty label set, every rotation avoids 1432 exactly when the word rooted at zero avoids both 321 and 2143 on its positive positions. Prepending zero to a decreasing triple gives 1432, and rotating a 2143 occurrence to start at its least entry gives 1432. Conversely, the order of a rotated occurrence in the rooted word yields a decreasing triple or a 2143 occurrence after zero.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.Avoids1432InEveryRotation`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.AvoidsDecreasing`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.IsSingleCycle`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoids1432_iff_minimum_rooted_avoids321_2143`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoids1432_iff_rooted_rotations`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.avoidsDecreasing_successorOfWord_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.count`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWordEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_bijective`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_ofFn_rotate`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_rotate`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_step`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_step_mod`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_successorOfWord`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.cycleWord_zero`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.enumerationStatement`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.formula`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.singleCycleEquivRootedWord`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord_cycleWordEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherRootedCycleBridge.successorOfWord_isSingleCycle`
