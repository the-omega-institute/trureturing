# Maximal run paths and word counts

## Abstract

Maximal run paths and word counts

Barrese, Elder, Harris and Simpson, Enumerating flat Fubini rankings, use independent order comparisons within a run and between successive run leaders. For each comparison use either strict increase or weak increase. Runs are the maximal contiguous blocks and leaders are their first letters.

On an alphabet of size m, a row is a forced leader followed by the sorted tail of a specified content vector. A cut follows a strict row at a tie or descent and follows a weak row at a strict descent. The next leader satisfies the independently chosen leader comparison.

**Theorem 1.1 (The two coefficient questions).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.pathCoeff_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.pathCoeff_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix an alphabet of size m and a positive run count k. The first coefficient fixes the multiplicity of every letter and both the strict and weak run counts. The second fixes total length and the multiplicity of one marked letter. For either question, sum the products of the row weights over legal leader and tail allocations with the specified data. The sum counts precisely the corresponding words with the chosen flattening convention and k maximal runs. The inverse reads the leader and tail counts of every maximal run. Each count is at most the length of the word. Monotonicity reconstructs the tail uniquely.

At a junction a tie contributes one strict cut. A descent contributes one strict cut and one weak cut. The finite sum checks the maximality and leader comparisons at each junction.

**Theorem 1.2 (Both run degrees on the same word).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.path_degree_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.path_degree_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a legal nonempty row path and either choice of tested comparison, the tested run count of the concatenation is one plus the path degree for that test. Repeated letters inside a weak row add strict cuts. At a junction a tie adds a strict cut and a descent adds both cuts.

## References

- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.pathCoeff_eq_card`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.path_degree_eq`
