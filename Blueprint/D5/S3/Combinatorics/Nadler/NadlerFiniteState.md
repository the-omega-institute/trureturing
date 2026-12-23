# Finite-state enumeration with bounded jumps

## Abstract

An effective DFA and exact length counts for finite pattern avoidance.

**Definition 1.1 (Construction of the automaton).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.automaton`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerFiniteState.automaton` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a jump bound m and any finite forbidden list, construct a deterministic automaton over the 2m + 1 letters from −m through m. Boolean tracks encode positions by singleton sets and quantify over arbitrary sets. A vertex is reachable when every successor-closed set containing the start contains that vertex. Products implement conjunction and complementation negates acceptance. Projecting a Boolean track uses nondeterministic relabeling and the finite subset construction. This construction is independent of n.

**Definition 1.2 (Accepted words and permutations).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.acceptedWordsEquiv`

*Formalization.* `D5/S3/Combinatorics/Nadler/NadlerFiniteState.acceptedWordsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every n, the successor encoding is a bijection from the bounded-jump permutations of length n that avoid the list to length-n words accepted by the constructed automaton. Each forbidden pattern has its own test. The empty word is accepted exactly when the empty permutation avoids the list. A pattern of length zero occurs in every permutation.

**Theorem 1.3 (Exact accepted-word count).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Nadler/NadlerFiniteState.count_eq` (`✓ std3`). ∎

*Resolves.* `Problems/nadler-2026-bounded-jump-finite-state` (proved) by `D5/S3/Combinatorics/Nadler/NadlerFiniteState.count_eq`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"nadler-2026-bounded-jump-finite-state","declaration_gid":"D5/S3/Combinatorics/Nadler/NadlerFiniteState.count_eq","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

At length zero the suffix count is one at an accepting state and zero elsewhere. Each next count sums the previous counts at the successors over all alphabet letters. Decomposing a nonempty word by its first letter proves that the start-state count equals the number of accepted words of that length. The bijection makes this the exact permutation count. For the singleton increasing pattern of length k, this counts permutations with no increasing subsequence of length k. For positive k, this is precisely the condition that the longest length is at most k − 1.

**Theorem 1.4 (Binary size of the suffix counts).**

Lean statement: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.table_binary_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Nadler/NadlerFiniteState.table_binary_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write A = 2m + 1 and Q for the state set. Every count at length t and every nonnegative partial sum is at most A to the power t. At lengths at most n this fits in 1 + n times (1 + floor(log2 A)) binary digits. After precomputing the transition table, the recurrence uses at most n times |Q| times A additions with indexed lookup. Using ordinary binary addition, two count rows and sequential scans if necessary costs O(f(m,F) (n + 1)^2) bit operations, including construction, for a computable f. The finite-set table lookup in Lean adds a factor depending only on the automaton.

## References

- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.acceptedWordsEquiv`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.automaton`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.count_eq`
- Truth anchor: `D5/S3/Combinatorics/Nadler/NadlerFiniteState.table_binary_bound`
- Dependency: [D5/S3/Combinatorics/Nadler/NadlerSuccessorCode](NadlerSuccessorCode.md)
