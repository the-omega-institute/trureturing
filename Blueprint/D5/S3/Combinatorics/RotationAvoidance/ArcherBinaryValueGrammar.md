# Value-Side Binary Run Grammars

## Abstract

The final bit determines how the two value-side obstructions translate into a binary run form.

**Theorem 1.1 (Long internal runs with endpoints zero and one).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar.length_four_value_long_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar.length_four_value_long_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For a nonempty bit word starting at zero and ending at one, at least one of the two value-side run obstructions occurs exactly when an internal run has length at least two. The final one guarantees a right flank for the low obstruction's zero run. The initial zero guarantees a left flank for the high obstruction's one run.

**Theorem 1.2 (Value grammar for the length-three cutoff).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar.value_three_grammar_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar.value_three_grammar_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A nonempty bit word belongs to the value length-three grammar exactly when its endpoints are zero, some one precedes a zero, and both value-side run obstructions are absent. Its form is a nonempty zero block, zero or more copies of 10, a nonempty one block, and one terminal zero.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar.length_four_value_long_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar.value_three_grammar_iff`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts](ArcherBinaryRunCounts.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherPositionCutoffs](ArcherPositionCutoffs.md)
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherValueBinaryCutoffs](ArcherValueBinaryCutoffs.md)
