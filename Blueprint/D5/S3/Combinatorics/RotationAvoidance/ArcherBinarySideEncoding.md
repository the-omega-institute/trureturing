# Binary Encodings of Rooted Permutation Words

## Abstract

Sorting by bit gives the positional decoder. Inverting the decoded word gives the value-interval decoder.

**Definition 1.1 (Positional bit order).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.POrder`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.POrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A word has the positional bit order if it lists the zero-labeled values in increasing order and then the one-labeled values in increasing order. The inverse word gives the position of each value.

**Definition 1.2 (Crossing bits).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.Crosses`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.Crosses` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The bits cross if some one-labeled value is smaller than a zero-labeled value.

**Theorem 1.3 (Crossing detects a nonidentity word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_ne_identity_iff_crosses`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_ne_identity_iff_crosses` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A word in positional bit order differs from the identity exactly when the bits cross. Sorting reverses the order of the two labels in a crossing.

**Theorem 1.4 (A descent determines the cut).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.positionBlock_cut_eq_of_adjacentDescent`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.positionBlock_cut_eq_of_adjacentDescent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

If a cut makes both position blocks increasing, an adjacent descent must straddle it. The cut index is the index of the right endpoint of the descent.

**Theorem 1.5 (Unique descent of a nonidentity two-block word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.existsUnique_adjacentDescent_of_positionBlocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.existsUnique_adjacentDescent_of_positionBlocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Every nonidentity word with two increasing position blocks has exactly one adjacent descent.

**Theorem 1.6 (Cut description of positional bit order).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_iff_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_iff_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Positional bit order holds exactly when a cut at or before the word length makes both blocks increasing and the bits mark the values of the first block by zero and those of the second by one.

**Theorem 1.7 (Unique positional bits for nonidentity words in initial-zero decoding).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_color_unique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_color_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

If two bit functions put the same nonidentity word in positional bit order, they agree on every label. Both must use the cut at the unique descent. This includes the positional decoder's bit functions with initial zero.

**Definition 1.8 (Positional decoding bijection).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.positionSideEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.positionSideEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Crossing bit functions whose bit at label zero is zero correspond bijectively to nonidentity permutation words starting at zero with two increasing position blocks. The reverse map reads each label's block at the descent.

**Theorem 1.9 (Bit order of the positional decoder).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_positionSideEquiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_positionSideEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For every input of the positional bijection, the output word lists the labels in the input's positional bit order.

**Theorem 1.10 (Successor cutoffs in positional bits).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_successor_cutoffs`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_successor_cutoffs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Take a word in positional bit order with bit zero at label zero. Its cyclic successor permutation avoids decreasing triples exactly when there is no long internal run and the bits do not both cross and end in one. It avoids decreasing quadruples exactly when a long internal run and a final one do not occur together. A long internal run has at least two equal bits flanked on both sides by the opposite bit.

**Theorem 1.11 (Inversion exchanges the two decompositions).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.shufflesIncreasingValueIntervals_iff_symm_positionBlocks`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.shufflesIncreasingValueIntervals_iff_symm_positionBlocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A permutation word shuffles two increasing value intervals exactly when its inverse is increasing on two position blocks.

**Definition 1.12 (Value-interval decoding bijection).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.valueSideEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.valueSideEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Inverting the positional decoder gives a bijection from crossing bit functions starting with zero to nonidentity permutation words starting at zero that shuffle two increasing value intervals. The input bit at each position records the interval of its output value.

**Theorem 1.13 (Bit order of the inverse value word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_symm_valueSideEquiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_symm_valueSideEquiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The inverse of the value-decoded word puts the input bits in positional bit order. This makes each bit of the original input readable from the value interval at its position.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.Crosses`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.POrder`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.existsUnique_adjacentDescent_of_positionBlocks`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_color_unique`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_iff_cut`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_ne_identity_iff_crosses`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_positionSideEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_successor_cutoffs`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.pOrder_symm_valueSideEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.positionBlock_cut_eq_of_adjacentDescent`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.positionSideEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.shufflesIncreasingValueIntervals_iff_symm_positionBlocks`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.valueSideEquiv`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs](ArcherPositionCutoffs.md)
