# Kravitz’s nonhook question

## Abstract

Kravitz’s nonhook question

**Theorem 1.1 (Every nonhook partition has a negative chromatic Schur coefficient).**

Lean statement: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result.result` (`✓ std3`). ∎

*Resolves.* `Problems/kravitz-2026-nonhook-chromatic-schur` (proved) by `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kravitz-2026-nonhook-chromatic-schur","declaration_gid":"D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Noah Kravitz (2026). *e-positive partitions for chromatic symmetric functions*. DOI: [10.48550/arXiv.2606.10176](https://doi.org/10.48550/arXiv.2606.10176). URL: <https://arxiv.org/abs/2606.10176v2>.

*Acknowledgement.* Harry Tamvakis (2013). *The theory of Schur polynomials revisited*. DOI: [10.48550/arXiv.1008.3094](https://doi.org/10.48550/arXiv.1008.3094). URL: <https://arxiv.org/abs/1008.3094v2>.

*Commentary.*

For every natural n and every partition of n whose decreasing parts have second entry at least two, there are k, the tuple λ on Fin (k + 2) listing those parts, endpoints l < r, and a positive weakly decreasing shore-size vector on the same index set. The vector is obtained from λ by adding one at l and subtracting one at r. The complete multipartite graph has n vertices and is connected. The interval is a maximal constant block of parts at least two, or l and r are the first and second rows with distinct parts and no part of size at least two is repeated.

For every natural number of extra colors, use the proper-coloring polynomial of this same graph in k + 2 plus that many variables, and pad λ by that many zeros. There is a finite set of weakly decreasing nonnegative tuples containing the padded tuple such that the polynomial in the fraction ring is the sum of the corresponding Schur determinant quotients weighted by their integral Schur coefficients.

At the padded tuple, that coefficient is −(r − l) times the product of the factorials of the shore-size multiplicities and is strictly negative. At the shore count the signed contributions are the adjacent transpositions in the transferred interval. Zero specialization proves equality at every larger finite palette.

Kravitz poses the question in §1.2. To compare the ordinary coefficient with the Lean result, set all but the first m variables to zero. This retains exactly the proper colorings in those m colors. Littlewood’s tableau formula makes the Schur functions with more than m parts vanish. Cauchy’s bialternant formula gives the determinant quotients for the remaining partitions, padded with zeros. See Tamvakis, §3.2, equation (24), and equation (1).

After embedding the specialized expansion in the fraction field, multiplication by the nonzero Vandermonde and extraction at the strictly decreasing staircase-shifted index recover the ordinary coefficient for m at least the length of λ. Lean proves the finite expansion, extraction and stability. The ordinary symmetric-function identification uses the classical identities above.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Result.result`
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Nonhook](Nonhook.md)
- Dependency: [D5/S3/Combinatorics/Graph/Chromatic/KravitzNonhook/Stability](Stability.md)
