# Integer {2}-domination of four-row grids

## Abstract

The integer {2}-domination number of the four-row Cartesian grid has an exact formula for every width at least 49.

**Theorem 1.1 (Lee–Liu Conjecture 3.7).**

$$\forall (n : \mathbb{N}), (49 \le n) \Rightarrow (\operatorname{gamma2}\left(4, n\right) = 2 \cdot n - \operatorname{Nat}.\operatorname{div}\left(n - 9, 10\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination.result` (`✓ std3`). ∎

*Resolves.* `Problems/lee-liu-2025-integer-two-domination-four-row` (proved) by `D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lee-liu-2025-integer-two-domination-four-row","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jia-Ying Lee; Chia-An Liu (2025). *The integer {2}-domination number of grids*. DOI: [10.48550/arXiv.2502.00134](https://doi.org/10.48550/arXiv.2502.00134). URL: <https://arxiv.org/abs/2502.00134>.

*Commentary.*

For a width n at least 49, the padded-column equivalence converts a dominating function on the Cartesian product of paths with row count four into a legal column word of the same weight. The reverse conversion gives a dominating function from any such word. The path lower bound applies to every word, and the ten-column construction attains it in each residue class. Thus the minimum weight is the displayed natural-number expression. This is Conjecture 3.7 on page 18 of arXiv:2502.00134v1.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowIntegerDomination.result`
- Dependency: [D5/S3/Combinatorics/Graph/Domination/LeeLiuFourRowCertificate](LeeLiuFourRowCertificate.md)
- Dependency: [D5/S3/Combinatorics/Graph/Domination/LeeLiuThreeRowIntegerDomination](LeeLiuThreeRowIntegerDomination.md)
