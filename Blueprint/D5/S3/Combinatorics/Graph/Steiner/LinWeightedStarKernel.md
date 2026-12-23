# Identifying weighted-star mixtures

## Abstract

The first-pair sum and ordered tail determine a signed mixture on a sufficiently small palette.

**Theorem 1.1 (Identifiability from the first pair and ordered tail).**

$$\operatorname{StrictMono}\left(\mathit{palette}\right) \Rightarrow \left(m \le 2 \cdot n - 2 \Rightarrow \operatorname{Injective}\left(\operatorname{law}\left(\mathit{palette}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarKernel.law_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fangyuan Lin (2026). *What random subtree lengths reveal about trees*. DOI: [10.48550/arXiv.2612.02091](https://doi.org/10.48550/arXiv.2612.02091). URL: <https://arxiv.org/abs/2612.02091v1>.

*Commentary.*

Write m for the palette size and n = r + 2 for the number of leaves. A profile is a sorted tuple of n palette indices. Each ordering permutes the distinct leaf vertices uniformly, including when their lengths agree. The reading consists of the sum of the first two lengths and the remaining lengths in order.

Choose a profile in the support of the difference of the two masses which maximizes the sum of the powers 3^i of its indices i. The palette bound forces two indices to be equal or consecutive. Put those leaves first. For a different profile with the same reading, the tail agrees and its first pair must have a larger maximum index. The score of that pair then exceeds the score of the chosen pair. Only the chosen profile can contribute a nonzero mass at this reading.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarKernel.law_injective`
