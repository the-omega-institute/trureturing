# The second-order constant for square tilings

## Abstract

The normalized logarithm of the number of square tilings of the binary cube has the GKW limit.

**Theorem 1.1 (The square-tiling limit).**

$$\operatorname{Tendsto}\left((\operatorname{fun} (d : \mathbb{N}) \mapsto \frac{\operatorname{log}\left(\operatorname{f}\left(d\right)\right)}{2^{d - 1}} - \operatorname{log}\left(d\right)), \operatorname{atTop}, (\mathcal{N}(\frac{-(3 + \operatorname{log}\left(2\right))}{2}))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SquareTilings/SquareTilingLimit.gkw_square_tiling_constant` (`✓ std3`). ∎

*Citation.* Jinghua Deng (2026). *Counting subcube partitions with a bound on the dimension*. DOI: [10.48550/arXiv.2612.24354](https://doi.org/10.48550/arXiv.2612.24354). URL: <https://arxiv.org/abs/2612.24354v1>.

*Commentary.*

Let f(d) count the partitions of the binary d-cube into coordinate subcubes with exactly two free coordinates. The limit takes d to infinity over the natural numbers, divides the natural logarithm of f(d) by the power of two with exponent d minus one, and subtracts the natural logarithm of d.

The upper bound exposes the tile of each vertex in a random priority order and estimates the resulting conditional entropy. For the lower bound, independently mark available squares in each round, remove the vertices incident to every mark, and retain the isolated marked squares in the packing. Weight the histories by their conditional probabilities and count the distinct partial tilings after accounting for their possible labels and the discarded marks. Group the partial tilings by their uncovered vertices. Four copies with the same uncovered set are filled in dimension d plus two by squares through the four copies of each uncovered vertex.

Guo, Kuang and Wang ask for this constant in Section 8 after Problem 8.1. Zixuan He obtains it in Theorem 2 by a random greedy lower bound. Jinghua Deng obtains a quantitative error term in Theorem 1.4 using a weighted reflection argument.

## References

- Truth anchor: `D5/S3/Combinatorics/SquareTilings/SquareTilingLimit.gkw_square_tiling_constant`
