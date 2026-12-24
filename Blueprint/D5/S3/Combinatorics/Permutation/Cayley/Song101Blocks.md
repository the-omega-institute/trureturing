# Minimum deletion for bounded-block Cayley words

## Abstract

Minimum deletion for bounded-block Cayley words

**Definition 1.1 (The bounded minimum-block fiber).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.removeMinimum`

*Formalization.* `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.removeMinimum` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Remove a minimum block of size s and retain its position set. The remaining word uses one fewer rank and retains every surviving block size. The inverse builds a word by inserting the new minimum at the marked positions and adding one to every surviving rank. This works for each positive s within a uniform block bound b.

**Theorem 1.2 (Exact-grade cardinality of bounded words).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.card_boundedWord_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.card_boundedWord_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Group the minimum-deletion equivalences by their positive size s. The discarded marks contribute binomial(n, s) and all remaining ranks are counted at length n − s.

**Theorem 1.3 (Exact-grade recurrence for 1111).**

Lean statement: `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.rankAvoiderCount_1111_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.rankAvoiderCount_1111_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sebastian Song (2026). *Length-four pattern avoidance in Cayley permutations via combinatorial species*. DOI: [10.48550/arXiv.2612.04388](https://doi.org/10.48550/arXiv.2612.04388). URL: <https://arxiv.org/abs/2612.04388v1>.

*Commentary.*

Use the bound three and identify bounded words with native 1111 avoiders. Each summand adds one new block of size one, two or three. At grade zero only the empty word contributes.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.card_boundedWord_succ`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.rankAvoiderCount_1111_succ`
- Truth anchor: `D5/S3/Combinatorics/Permutation/Cayley/Song101Blocks.removeMinimum`
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1011111](Song1011111.md)
- Dependency: [D5/S3/Combinatorics/Permutation/Cayley/Song1015](Song1015.md)
