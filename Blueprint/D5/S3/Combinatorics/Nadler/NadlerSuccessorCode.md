# Successor words for bounded-jump permutations

## Abstract

Value-indexed codes for bounded-jump pattern-avoiding permutations.

Section 9.2 of Nathaniel Nadler's 123-Avoiding Permutations with an Adjacency Constraint defines the permutations by avoidance and an absolute bound on adjacent differences. The paper uses values from 1 through n. Subtracting 1 gives the Lean representation on Fin n and preserves both differences and strict order.

**Definition 1.1 (Bounded-jump avoiding permutations).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.Permutations`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.Permutations` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A permutation has every adjacent absolute difference at most m. An occurrence of a classical pattern is a strictly increasing selection of positions with exactly the same pairwise value comparisons as the pattern. Every pattern in the finite list is forbidden.

**Definition 1.2 (Path and pattern constraints on words).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.ValidCode`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.ValidCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At position x, a nonzero letter d points to position x + d. Zero marks the terminal position. A nonempty legal path has one terminal, an in-range successor at every nonterminal, and a start that reaches every position. The empty word satisfies the path condition. To detect a pattern, select distinct vertices in directed path order and compare their natural values.

**Definition 1.3 (Exactly one word for each permutation).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.successorCodeEquiv`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.successorCodeEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Encode each value by its signed displacement to the next value, with zero at the last value. Conversely, follow the unique successors from a start that reaches every position. The terminal must be visited, and repetition before its first visit would prevent reaching it. This traversal recovers every vertex exactly once. Its order turns reachability of distinct vertices into strict order in the permutation. Thus avoidance is preserved in both directions, including for the empty permutation.

## References

- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.Permutations`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.ValidCode`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerSuccessorCode.successorCodeEquiv`
