# Positional Binary Run Grammars

## Abstract

Endpoint bits and internal runs characterize the positional length-three words and the length-four exceptions.

The bits are read in label order. An internal run is a maximal constant block with a bit on each side. When all internal runs have length one, the word alternates between its first and last constant blocks.

**Theorem 1.1 (Positional grammar for the length-three cutoff).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar.position_three_grammar_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar.position_three_grammar_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A nonempty bit word has the positional grammar exactly when it starts and ends with zero, some one precedes a zero, and every internal run has length one. Its form is a nonempty initial zero block, at least one copy of 10, and any number of further zeros.

**Theorem 1.2 (Grammar of the length-four exceptions).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar.length_four_exception_grammar_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar.length_four_exception_grammar_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A nonempty bit word has the exception grammar exactly when it starts with zero, ends with one, and every internal run has length one. Its form is a nonempty zero block, zero or more copies of 10, and a nonempty one block.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar.length_four_exception_grammar_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar.position_three_grammar_iff`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts](ArcherBinaryRunCounts.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding](ArcherBinarySideEncoding.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs](ArcherPositionCutoffs.md)
