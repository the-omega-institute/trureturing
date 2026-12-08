# The bit-decorated bijection for Question 9.4

## Abstract

Two-label deletion gives the bit-decorated odd-block bijection.

**Definition 1.1 (The corrected partition bijection).**

$$\forall m, r: \mathbb{N}, \operatorname{Source}\left(m, r\right) \equiv \operatorname{Target}\left(m, r\right) \times (\operatorname{Fin}\left(m\right) \to Bool)$$

*Formalization.* `D5/S3/Combinatorics/Partitions/OddBlocks/FiberBijection.q94Equiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

The two-singleton branch appends a record after recursion. The other branches append two ordinary letters and their bits, using the order of the remaining blocks by minimum. The reverse map uses the empty final segment to select singleton insertion. A nonempty even final segment supplies two letters and two bits for deletion in the target and ordered insertion in the source.

**Theorem 1.2 (Uniform fibers over the corrected target).**

$$\forall m, r: \mathbb{N}, \exists f: \operatorname{Source}\left(m, r\right) \to \operatorname{Target}\left(m, r\right), \forall P: \operatorname{Target}\left(m, r\right), \operatorname{card}\left(\{Q: \operatorname{Source}\left(m, r\right) \mid \operatorname{f}\left(Q\right) = P\}\right) = 2^{m}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/OddBlocks/FiberBijection.q94_even_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard Ehrenborg, Alex Happ, Dustin Hedmark, Cyrus Hettle (2017). *Box polynomials and the excedance matrix*. DOI: [10.48550/arXiv.1708.09804](https://doi.org/10.48550/arXiv.1708.09804). URL: <https://arxiv.org/abs/1708.09804v1>.

*Commentary.*

Projecting the bijection to its partition coordinate leaves one free bit at each of the m excess positions. At m = 0 the discrete partition corresponds to the empty bit string. At r = 0 and m > 0 both partition carriers are empty. For odd m the corrected target and source are both empty.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberBijection.q94Equiv`
- Truth anchor: `D5/S3/Combinatorics/Partitions/OddBlocks/FiberBijection.q94_even_tail`
- Dependency: [D5/S3/Combinatorics/Partitions/OddBlocks/LastTwoDeletion](LastTwoDeletion.md)
