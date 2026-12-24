# How a shortest reset bounds every minimal reset

## Abstract

Bound deletion-minimal binary reset lengths using permutation orders.

**Definition 1.1 (Order of a permutation).**

Lean statement: `D5/S0/Automata/BinaryReset.landau`

*Formalization.* `D5/S0/Automata/BinaryReset.landau` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Among permutations on a fixed number of states, take the largest order. Each unary transition acts as a permutation on its periodic points. Fixing the remaining points extends this action to a permutation on the original state space.

**Definition 1.2 (Synchronization).**

Lean statement: `D5/S0/Automata/BinaryReset.Resets`

*Formalization.* `D5/S0/Automata/BinaryReset.Resets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the word starting at each state of a complete binary automaton. A reset has singleton image, independently of the start state and accepting set.

**Definition 1.3 (Scattered deletion).**

Lean statement: `D5/S0/Automata/BinaryReset.Minimal`

*Formalization.* `D5/S0/Automata/BinaryReset.Minimal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A minimal reset admits no shorter resetting subsequence. The deleted letters may occupy several disjoint intervals.

**Definition 1.4 (Attained lengths).**

Lean statement: `D5/S0/Automata/BinaryReset.lengths`

*Formalization.* `D5/S0/Automata/BinaryReset.lengths` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix the number of states and the shortest reset length. Collect the lengths of all minimal resets across all such machines.

**Definition 1.5 (Extremal length).**

Lean statement: `D5/S0/Automata/BinaryReset.longest`

*Formalization.* `D5/S0/Automata/BinaryReset.longest` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the supremum of the attained lengths in the natural numbers. The empty class gives zero. Boundedness is needed to recover a largest element for a nonempty class.

**Theorem 1.6 (Bounding the longest minimal reset).**

Lean statement: `D5/S0/Automata/BinaryReset.result`

*Proof.* Machine-checked in Lean as `D5/S0/Automata/BinaryReset.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a shortest reset of length at least three. If a minimal reset contains it as a subsequence, their lengths agree. Otherwise match greedily until the first missing letter. Each intervening block uses just the other letter. The first block can be shortened once the image stabilizes and the last once the action on the periodic points is injective. Each has length at most the number of states minus one. In an interior block the entire map repeats after a permutation period. At most the threshold minus two such blocks pay for that period. Adding the matched letters gives the stated bound and hence attainment in every nonempty class.

## References

- Truth anchor: `D5/S0/Automata/BinaryReset.Minimal`
- Truth anchor: `D5/S0/Automata/BinaryReset.Resets`
- Truth anchor: `D5/S0/Automata/BinaryReset.landau`
- Truth anchor: `D5/S0/Automata/BinaryReset.lengths`
- Truth anchor: `D5/S0/Automata/BinaryReset.longest`
- Truth anchor: `D5/S0/Automata/BinaryReset.result`
- Dependency: [D5/S0/Automata/FernauRystsovIntermediateReset](FernauRystsovIntermediateReset.md)
