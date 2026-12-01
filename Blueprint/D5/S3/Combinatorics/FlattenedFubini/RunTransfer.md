# Maximal run paths and word counts

## Abstract

Maximal run paths and word counts

Barrese, Elder, Harris and Simpson, Enumerating flat Fubini rankings, use independent order comparisons within a run and between successive run leaders. For each comparison use either strict increase or weak increase. Runs are the maximal contiguous blocks and leaders are their first letters.

On an alphabet of size m, a row is a forced leader followed by the sorted tail of a specified content vector. A cut follows a strict row at a tie or descent and follows a weak row at a strict descent. The next leader satisfies the independently chosen leader comparison.

**Theorem 1.1 (One transferable cardinality identity).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.pathCoeff_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.pathCoeff_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix an alphabet of size m, a tail bound n and a positive run count k. Let P be a predicate on words implying length at most n, and let Q be a decidable predicate on k rows agreeing with P after concatenation on legal row paths. The finite sum over k leaders and their tail allocations bounded by n, with weight given by the product of the transition and terminal coefficients and filter Q, is the cardinality of P-words with the chosen flattening convention and k maximal runs. The inverse reads the leader and tail counts of every maximal run. Each count is at most the length of the word. Monotonicity reconstructs the tail uniquely.

**Theorem 1.2 (Equality and descent at a junction).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.transition_formula`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.transition_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an allowed leader pair, a strict-run junction has a contribution of degree (1,0) equal to the row coefficient restricted to maximum at most the next leader minus the coefficient restricted to maximum strictly below it. For either run convention the degree (1,1) contribution is the unrestricted coefficient minus the coefficient with maximum at most the next leader. All other contributions vanish. Disallowed leader pairs have coefficient zero.

**Theorem 1.3 (Both run degrees on the same word).**

Lean statement: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.path_degree_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.path_degree_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a legal nonempty row path and either choice of tested comparison, the tested run count of the concatenation is one plus the path degree for that test. Repeated letters inside a weak row add strict cuts. At a junction a tie adds a strict cut and a descent adds both cuts.

## References

- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.pathCoeff_eq_card`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.path_degree_eq`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/RunTransfer.transition_formula`
