# Seven-coordinate transfer certificates

## Abstract

Sparse successor certificates for height seven and width seven.

**Theorem 1.1 (Successor multiplicities for every column).**

Lean statement: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.column_bag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.column_bag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any vector of 2187 class labels in Fin 50 and any table of 50 lists of those labels. Suppose their ordered natural-number entries agree with the checked column class labels and quotient rows. For every code from 0 through 2186, the multiset of labels of its actual column successors is the checked row for its class, including all multiplicities. For each coordinate the enumeration uses exactly the ternary digits allowed by the horizontal and two diagonal bonds.

**Theorem 1.2 (Successor multiplicities for every proper word).**

Lean statement: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.word_bag`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.word_bag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take any vector of 2187 class labels in Fin 20 and any table of 20 lists of those labels. Suppose their ordered natural-number entries agree with the checked word labels and quotient rows. For every code whose decoded length-seven word is proper, the multiset of labels of its actual proper successors under the two diagonal bonds is the checked row for its class, including all multiplicities.

**Theorem 1.3 (Initial vector, power steps and terminal relation).**

Lean statement: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.word_power_table`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.word_power_table` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the 20 quotient rows, the 21 integer vectors of length 20 and the 20 signed lag coefficients agree entrywise and in order with the checked word data. The vector at exponent zero is one in every coordinate. At every index from zero through 19 the next vector is the quotient matrix times the current vector. The vector at index 20 is the sum of the coefficient at index j times the vector at index 19 minus j over all indices j from zero through 19.

## References

- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.column_bag`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.word_bag`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/Seven/HardinSevenCertificate.word_power_table`
- Dependency: [D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinHeightSevenSuffixPowers](../HardinHeightSevenSuffixPowers.md)
