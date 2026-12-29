# An eighteen-word anticode and the identity anchor

## Abstract

An explicit eighteen-member admissible Ulam anticode and a cardinality-preserving relabelling to the identity.

**Definition 1.1 (The identity word).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.anchor`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.anchor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The identity in one-line notation is [0, 1, 2, 3, 4].

**Definition 1.2 (Ordered common subsequences).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.HasCommonSubsequence`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.HasCommonSubsequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two words share an ordered subsequence of length k if a list of length k occurs in both, in the same order.

**Definition 1.3 (Omitting every ordered triple somewhere).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.NoCylinder`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.NoCylinder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each ordered triple of distinct symbols, some family member omits it as a subsequence. The cylinder of a triple consists of all permutations containing it.

**Definition 1.4 (Omitting a length-four subsequence at every center).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.NoRadiusOneBall`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.NoRadiusOneBall` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each permutation center, some family member shares no common subsequence of length four with it.

**Definition 1.5 (Admissible word families).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.Admissible`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every member of an admissible family rearranges the identity word, and every pair shares an ordered subsequence of length three. The family must escape every triple cylinder and every radius-one Ulam ball. On five symbols, the Ulam distance is five minus the length of a longest common subsequence.

**Definition 1.6 (The published eighteen-word construction).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.paperFamily`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.paperFamily` (`✓ std3`).

*Citation.* Yubo Sun, Xiaochen Zhao, Gennian Ge (2026). *The Ulam diametric problem for permutations: structure, exact bounds, and stability*. URL: <https://arxiv.org/abs/2612.40620v1>.

*Commentary.*

Take the permutations of a, b, c, x, y in which x precedes y and at least two of a, b, c precede x. Choose the first two symbols in six ordered ways from a, b, c. The remaining symbol can go before x, between x and y, or after y. The finite set encodes these eighteen words using 0, 1, 2, 3, 4 in place of a, b, c, x, y.

**Theorem 1.7 (The finite witness has eighteen members).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.result`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Kernel evaluation checks that the encoded family has eighteen distinct members and satisfies word admissibility. The checks use all pairs of members, all ordered triples of distinct symbols, and all permutation centers.

**Definition 1.8 (Relabelling symbols in a word).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.relabel`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.relabel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A symbol permutation acts on a word by mapping each position's symbol. The resulting map on words is injective.

**Theorem 1.9 (Relabelling an admissible family to contain the identity).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.exists_anchored_relabel`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.exists_anchored_relabel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every admissible word family, a common bijection of the symbols maps it to an admissible family of the same size containing the identity. The radius-one condition at the identity supplies a member. Send each symbol of this member to its position, using that same relabelling throughout the family.

The relabelling is injective on words and preserves ordered subsequences. Pulling each triple and each ball center back along the inverse bijection preserves the two exclusion conditions.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.Admissible`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.HasCommonSubsequence`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.NoCylinder`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.NoRadiusOneBall`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.anchor`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.exists_anchored_relabel`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.paperFamily`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.relabel`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.result`
