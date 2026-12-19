# Sparse crossword rook counts

## Abstract

Complete rook counts on sparse crossword grids attain the Lewis–Won scale below square-root sparsity.

**Theorem 1.1 (Resolution of Lewis–Won Conjecture 2.4).**

Lean statement: `D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24.result` (`✓ std3`). ∎

*Resolves.* `Problems/lewis-won-conjecture-2-4` (proved) by `D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"lewis-won-conjecture-2-4","declaration_gid":"D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Joel Brewster Lewis, Robert Won (2026). *Non-attacking rook placements on crossword grids*. DOI: [10.48550/arXiv.2609.03081](https://doi.org/10.48550/arXiv.2609.03081). URL: <https://arxiv.org/abs/2609.03081v1>.

*Commentary.*

Conjecture 2.4 appears in §2, printed p. 6 of arXiv:2609.03081v1. A board with k black cells is an arbitrary set of white cells on an n-by-n grid whose complement has size k. A complete placement meets each maximal white run in each row and column exactly once.

Write B(n,k) = (n/2)⁴ᵏ (n−3k)! and let M(n,k) be the maximum placement count. For n > 0 and 4096k ≤ n, the logarithm of the centered board’s ratio to B is at least −4k²/n − 159k³/n². It is at most log(M/B), whose upper bound is −4k²/n + 904k³/n². At k = 0 both ratios equal one and M(n,0) = n!, including on the empty board at n = 0, where B(0,0) = 0! = 1.

For every nonnegative integer sequence k = o(n), eventually every board with k black cells obeys the bound B(n,k). If k²/n converges to a finite q, the maximal and centered ratios both converge to exp(−4q). Under k = o(n), the maximal ratio converges to one exactly when k = o(√n), where the centered board attains the same limit. At k = ⌊√n⌋ the limit is exp(−4).

Taking k = ⌊√(⌊√n⌋)⌋ gives a sequence with growing black count and ratio tending to one. Its black cells are the k consecutive diagonal cells starting at index ⌊(n−k)/2⌋.

For the upper bound, decompose placements by a partial matching of maximal white runs on special rows and columns, meaning lines with black cells. Each run is a vertex, and each rook at an intersection of two such runs gives an edge. Nested assignment capacities control single-interior-black lines. A weighted matching bound and the word deficit absorb the other line factors. For the lower bound, count the empty matching on the centered diagonal and sum the compatible special matching contributions. The logarithmic estimates on both sides retain the same quadratic term.

## References

- Truth anchor: `D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24.result`
