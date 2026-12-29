# Decreasing-Pattern Cutoffs in Value-Side Bits

## Abstract

Bit obstructions for the value-interval decoder characterize avoidance of decreasing triples and quadruples.

Read the bits in position order. For a decoded permutation word, its cyclic successor permutation maps each label to the next label in the word, sending the final label back to zero. Adjacency in the bit obstructions is taken within the word.

**Definition 1.1 (Low run obstruction).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.ValueLongLow`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.ValueLongLow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

There is a pair of adjacent zeros with a one at some earlier position.

**Definition 1.2 (High run obstruction).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.ValueLongHigh`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.ValueLongHigh` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

There is a pair of adjacent ones followed at later positions by a zero and then a one. The later zero and one may be separated from the pair and from each other.

**Theorem 1.3 (Avoidance of decreasing triples).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.avoidsDecreasing_three_valueSideEquiv_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.avoidsDecreasing_three_valueSideEquiv_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

Take an input to the value decoder, so its first bit is zero and some one precedes a zero. The decoded word's successor permutation avoids decreasing triples exactly when both run obstructions are absent and the final bit is zero.

**Theorem 1.4 (Avoidance of decreasing quadruples).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.avoidsDecreasing_four_valueSideEquiv_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.avoidsDecreasing_four_valueSideEquiv_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For the same decoder inputs, a decreasing quadruple occurs in the successor permutation exactly when the final bit is one and at least one of the low and high run obstructions occurs.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.ValueLongHigh`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.ValueLongLow`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.avoidsDecreasing_four_valueSideEquiv_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs.avoidsDecreasing_three_valueSideEquiv_iff`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding](ArcherBinarySideEncoding.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherValueCutoffs](ArcherValueCutoffs.md)
