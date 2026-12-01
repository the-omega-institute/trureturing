# A bijection for the shifted Pell sum

## Abstract

The bijection for the corrected Pell tiling identity.

**Definition 1.1 (The length-preserving correspondence).**

Lean statement: `D5/S3/Combinatorics/TwoTonedTilings/Pell.tilingPellEquiv`

*Formalization.* `D5/S3/Combinatorics/TwoTonedTilings/Pell.tilingPellEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Robert Davis and Gregory L. Simay (2020). *Further Combinatorics and Applications of Two-Toned Tilings (arXiv v1)*. URL: <https://arxiv.org/abs/2001.11089v1>.

*Commentary.*

For each natural n the domain is the disjoint union indexed by 0 ≤ i ≤ ⌊n/4⌋. Its i-th fiber consists of two-toned boards of length n+1 with 2i+1 red squares and 2i terminal white tiles. The target consists of length-n boards with two colors of monomer and one kind of domino.

Strip the terminal white tiles, saving their excess lengths, and split the remaining board at its red squares. Mark each white tile end with the first monomer color. The first two resulting gaps encode two binary segments with an intervening domino if both gaps are nonempty, or one binary segment with a free tail that distinguishes the other cases.

The remaining 2i gaps each contribute a domino followed by their end-marked word and the free tail from the corresponding terminal tile. The domino count recovers i by division by two. Its parity recovers the initial case, and splitting at dominoes recovers the ordered blocks. Reading monomer colors recovers the original white tiles and their excesses.

**Theorem 1.2 (The tiling sum).**

$$\forall n \in \mathbb{N},\; S\left(n\right) = P\left(n + 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TwoTonedTilings/Pell.tilingSum_eq_pell_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Robert Davis and Gregory L. Simay (2020). *Further Combinatorics and Applications of Two-Toned Tilings (arXiv v1)*. URL: <https://arxiv.org/abs/2001.11089v1>.

*Commentary.*

The sum S(n) adds the fiber cardinalities over precisely 0 ≤ i ≤ ⌊n/4⌋. The summand is a(2i, 2i+1, n−4i) in the notation where the terminal-white requirement is the first argument.

Splitting a Pell word at its first tile gives the Pell recurrence with initial board counts one and two. Thus the count is P(n+1) with P(0)=0 and P(1)=1. Both editions print P(n), which already fails for the one-red-square board at n=0. The shifted arithmetic is known from the source generating function. The correspondence above provides the combinatorial proof invited by the authors.

## References

- Truth anchor: `D5/S3/Combinatorics/TwoTonedTilings/Pell.tilingPellEquiv`
- Truth anchor: `D5/S3/Combinatorics/TwoTonedTilings/Pell.tilingSum_eq_pell_succ`
- Dependency: [D5/S1/Recurrence/PellCompanionGcd](../../../S1/Recurrence/PellCompanionGcd.md)
- Dependency: [D5/S3/Combinatorics/TwoTonedTilings/Carrier](Carrier.md)
