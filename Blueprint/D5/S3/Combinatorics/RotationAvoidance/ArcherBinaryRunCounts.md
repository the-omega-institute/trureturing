# Counting Binary Run Forms

## Abstract

Run parameters count the binary words that occur in the positional and value cutoff criteria.

**Definition 1.1 (Alternating pairs).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.alternatingPairs`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.alternatingPairs` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The list consists of q copies of the pair 10 and is empty for q equal to zero.

**Definition 1.2 (Length-four exception word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.exceptionWord`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.exceptionWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The word consists of a plus one zeros, q copies of 10, and d plus one ones.

**Definition 1.3 (Positional length-three word).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.positionThreeWord`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.positionThreeWord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The word consists of a plus one zeros, q plus one copies of 10, and b further zeros.

**Definition 1.4 (Length-four exception grammar).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsLengthFourException`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsLengthFourException` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A list belongs to the grammar if it is a length-four exception word for some natural parameters a, q, and d.

**Definition 1.5 (Positional length-three grammar).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsPositionLengthThree`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsPositionLengthThree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A list belongs to the grammar if it is a positional length-three word for some natural parameters a, q, and b.

**Definition 1.6 (Value length-three grammar).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsValueLengthThree`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsValueLengthThree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A list belongs to the grammar if it is a length-four exception word followed by a single zero.

**Definition 1.7 (Words with endpoints zero and one).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.End01`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.End01` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

A length-n bit function belongs to this type when its list in index order has first bit zero and last bit one.

**Theorem 1.8 (Reading the fixed endpoints).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.endpoints_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.endpoints_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For positive length, the list endpoint conditions are equivalent to evaluation yielding zero at index zero and one at index n minus one.

**Definition 1.9 (Run indices for length-four exceptions).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.RunsFour`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.RunsFour` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The pair (q, a) records the number of one runs minus one and the initial zero count minus one. Here q is less than n divided by two and a is less than one plus the difference between n and twice (q plus one). The bounds use natural-number arithmetic.

**Definition 1.10 (Run indices for length-three words).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.RunsTwo`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.RunsTwo` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The pair (q, a) uses the same run indices. Here q is less than (n minus one) divided by two and a is less than the difference between n and twice (q plus one). The bounds use natural-number arithmetic.

**Definition 1.11 (Run parameters for length-four exceptions).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.lengthFourExceptionEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.lengthFourExceptionEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The length-n exception words with fixed endpoints correspond bijectively to RunsFour. Reading the initial zeros and the one runs recovers the two indices. The total length then fixes the size of the final one block.

**Definition 1.12 (Run parameters for positional length-three words).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.positionThreeEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.positionThreeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The length-n positional words correspond bijectively to RunsTwo. The same two indices recover the initial block and the alternating pairs, and the total length fixes the number of trailing zeros, which may be zero.

**Definition 1.13 (Run parameters for value length-three words).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.valueThreeEquiv`

*Formalization.* `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.valueThreeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The length-n value words correspond bijectively to RunsTwo. For positive n, remove the last zero, read the run indices of the remaining exception word, and restore the last zero to invert the procedure. Both types are empty at n equal to zero.

**Theorem 1.14 (Count of length-four exceptions).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_exceptions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_exceptions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For every n, the fixed-endpoint exception class has cardinality n squared divided by four, with the quotient rounded down.

**Theorem 1.15 (Count outside the length-four exception grammar).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_candidates`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_candidates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For n at least two, the fixed endpoints leave n minus two free bits. Subtracting the exception count from two to that power gives the number of remaining words.

**Theorem 1.16 (Count outside the grammar for all lengths).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_candidates_all`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_candidates_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For n below two there are no words with the required endpoints. For all other n, the count is two raised to the power (n minus two), less the floor of n squared divided by four.

**Theorem 1.17 (Count of positional length-three words).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_position_length_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_position_length_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

For every n, the count is the square of the natural-number difference n minus one, divided by four and rounded down.

**Theorem 1.18 (Count of value length-three words).**

Lean statement: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_value_length_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_value_length_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kassie Archer, Ethan Borsh, Jensen Bridges, Christina Graves, Millie Jeske (2024). *Pattern-restricted cyclic permutations with a pattern-restricted cycle form*. DOI: [10.48550/arXiv.2408.15000](https://doi.org/10.48550/arXiv.2408.15000). URL: <https://arxiv.org/abs/2408.15000v1>.

*Commentary.*

The same run parameters give the same count on the value side for every n, namely the square of the natural-number difference n minus one, divided by four and rounded down.

## References

- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.End01`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsLengthFourException`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsPositionLengthThree`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.IsValueLengthThree`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.RunsFour`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.RunsTwo`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.alternatingPairs`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_candidates`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_candidates_all`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_length_four_exceptions`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_position_length_three`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.card_value_length_three`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.endpoints_iff`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.exceptionWord`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.lengthFourExceptionEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.positionThreeEquiv`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.positionThreeWord`
- Truth anchor: `D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryRunCounts.valueThreeEquiv`
- Dependency: [D5/S3/Combinatorics/RotationAvoidance/ArcherCountingArithmetic](ArcherCountingArithmetic.md)
