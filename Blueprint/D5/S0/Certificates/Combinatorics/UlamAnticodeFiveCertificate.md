# The finite search certificate

## Abstract

A kernel-checked include/exclude search covers large anchored cliques outside the ten ordered-triple cylinders.

The graph has one vertex for each of the 120 lexicographic ranks of five-letter permutation words. Rank zero is the identity. Two distinct ranks are adjacent when their words share a subsequence of length three, so the cliques encode families of Ulam diameter at most two.

**Theorem 1.1 (Subsequences and the lists used to test them).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.common_iff_hasCommonSubsequence`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.common_iff_hasCommonSubsequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two words and any length k, a length-k sublist common to both words exists exactly when their lists of length-k sublists have a common entry. This identifies the permutation model's common-subsequence condition with the word model's.

**Theorem 1.2 (The subsequence test).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.shared_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.shared_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two words and any length k, testing whether a length-k sublist of the first occurs among the length-k sublists of the second returns true exactly when they share an ordered subsequence of that length. The search uses length three to join distinct ranks and length four to test ball membership.

**Definition 1.3 (The ten cylinders through the identity).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.cylinders`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.cylinders` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Number the five symbols from one to five for the decimal codes. The ten length-three subsequences of the identity are 123, 124, 125, 134, 135, 145, 234, 235, 245, and 345. For each code, the corresponding cylinder consists of the ranks whose words contain that triple. A cylinder can contain a family through the identity only if its triple occurs in the identity.

**Definition 1.4 (Cliques for the Boolean adjacency relation).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Clique`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Clique` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Boolean adjacency test must return true on every ordered pair of distinct vertices in the clique.

**Definition 1.5 (The finite certificate tree).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Certificate`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Certificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every split node names a vertex and has an include subtree and an exclude subtree. A leaf directs the checker to test a size bound, a coloring bound, containment in a cylinder, or coverage by a target.

**Definition 1.6 (The finite color cover).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.cover`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.cover` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The cover is the union of the finite vertex blocks supplied by the coloring.

**Definition 1.7 (Independent coloring blocks).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.independent`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.independent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

independent tests that every pair in one coloring block is equal or nonadjacent.

**Definition 1.8 (Branching and leaf checks).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At a node, R is the selected set and P is the remaining candidate set. A split chooses a vertex in P. The include branch adds it to R and keeps only the other candidates to which it is adjacent. The exclude branch removes it from P. The checker requires both branches to pass.

A size leaf checks that the sum of the two set sizes is strictly below eighteen. A coloring leaf checks that the proposed blocks cover P and that each block is independent. A clique can take at most one vertex from each block, so the size of R plus the number of blocks must be strictly below eighteen. A container leaf checks that one listed container contains all of R and P. A covered leaf checks that one listed target contains all of R and P and has exactly eighteen vertices.

**Theorem 1.9 (Soundness for every large completion).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check_sound`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the checker accepts a tree at R and P for a Boolean adjacency relation on a type with decidable equality. Let F be a clique of size at least eighteen which contains R, is contained in the union of R and P, and is contained in none of the listed containers. Then F has size eighteen and is one of the listed targets.

Follow the include or exclude branch according to whether the split vertex belongs to F. The clique property keeps every remaining member of F in the support of the include branch. The size and coloring leaves contradict the size of F, and a container leaf contradicts its escape condition. At a covered leaf, inclusion in an eighteen-vertex target forces equality with that target.

**Definition 1.10 (Targets generated from representative codes).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.targets`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.targets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each of the 27 recorded actions chooses one of three representative code lists, a rank encoding a symbol relabelling, and a choice of position reversal. Apply that action to the codes and select the ranks whose words have one of the resulting codes. The list of these rank sets supplies the targets for covered leaves.

**Theorem 1.11 (Kernel acceptance of the fixed payload).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.accepted_eq_true`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.accepted_eq_true` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The acceptance flag evaluates to true in the kernel. The format checks verify 74 pages with at most 32 octets per page and only three in the final page. Decoding consumes the full stream. The checker starts with rank zero selected and its neighbors as candidates.

Each of the three representative rank sets has size eighteen, contains rank zero, forms a clique, and has a member outside each listed cylinder. At each of the 120 center ranks, each set has a member whose word shares no subsequence of length four with the center's word. For every increasing pair of representative indices, the checker also verifies that none of the 120 relabelling ranks, with either reversal choice, gives equality of the two code sets.

**Theorem 1.12 (Coverage at the anchored root).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.anchored_coverage`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.anchored_coverage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given acceptance, take a clique of at least eighteen vertices that contains rank zero and is contained in none of the ten listed cylinders. Every other member is a neighbor of zero, so the clique fits the root support. Checker soundness gives size eighteen and membership in the target list. Radius-one checks enter acceptance through the representatives.

**Definition 1.13 (Rank-to-permutation correspondence).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.WordBinding`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.WordBinding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

WordBinding asks for a bijection from the 120 ranks to the permutations of five symbols. At every rank, reading the corresponding permutation in position order must give the word stored at that rank.

**Definition 1.14 (Admissibility on permutations).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Admissible`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read each permutation as a word in position order. Distinct members must share an ordered subsequence of length three. Every word of length three must be omitted as a subsequence by some member. For each permutation center some member must share no subsequence of length four with that center.

**Definition 1.15 (The permutation classification proposition).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Result`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Result` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This proposition specifies three requirements on the permutation model. Admissible families have size at most eighteen. Each indexed representative is admissible and has size eighteen. For each admissible family of size eighteen, there is exactly one representative index with which the family shares an orbit under common relabelling and optional simultaneous reversal.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Admissible`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Certificate`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Clique`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Result`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.WordBinding`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.accepted_eq_true`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.anchored_coverage`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check_sound`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.common_iff_hasCommonSubsequence`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.cover`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.cylinders`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.independent`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.shared_iff`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.targets`
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFive](UlamAnticodeFive.md)
