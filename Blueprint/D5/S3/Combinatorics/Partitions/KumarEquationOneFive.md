# A combinatorial proof of Kumar's Gaussian binomial identity

## Abstract

A weight-preserving bijection gives the purely combinatorial proof sought after Kumar's Theorem 1.10.

**Definition 1.1 (The Gaussian product quotient).**

Lean statement: `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.paperBinomial`

*Formalization.* `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.paperBinomial` (`✓ std3`).

*Citation.* C. P. Anil Kumar (2020). *A Combinatorial Identity for the p-Binomial Coefficient Based on Abelian Groups*. DOI: [10.48550/arXiv.1912.10725](https://doi.org/10.48550/arXiv.1912.10725). URL: <https://arxiv.org/abs/1912.10725v2>.

*Commentary.*

Definition 1.6 on page 3 of arXiv:1912.10725v2 gives the product of the descending factors p^n − 1 through p^(n−k+1) − 1 divided by the product of p^i − 1 for i from 1 to k. The empty product gives one at k = 0, and the coefficient is zero at k > n.

**Definition 1.2 (The partitions in equation (1.5)).**

Lean statement: `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.PrintedPartition`

*Formalization.* `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.PrintedPartition` (`✓ std3`).

*Citation.* C. P. Anil Kumar (2020). *A Combinatorial Identity for the p-Binomial Coefficient Based on Abelian Groups*. DOI: [10.48550/arXiv.1912.10725](https://doi.org/10.48550/arXiv.1912.10725). URL: <https://arxiv.org/abs/1912.10725v2>.

*Commentary.*

Theorem 1.10 on page 5 indexes the sum by lists of positive weakly decreasing parts with sum n + 1 and first part s = k + 1. A following zero supplies the final adjacent pair.

**Theorem 1.3 (The weighted bijection and its evaluation at primes).**

Lean statement: `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.result` (`✓ std3`). ∎

*Resolves.* `Problems/kumar-2020-gaussian-binomial-combinatorial-proof` (proved) by `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kumar-2020-gaussian-binomial-combinatorial-proof","declaration_gid":"D5/S3/Combinatorics/Partitions/KumarEquationOneFive.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* C. P. Anil Kumar (2020). *A Combinatorial Identity for the p-Binomial Coefficient Based on Abelian Groups*. DOI: [10.48550/arXiv.1912.10725](https://doi.org/10.48550/arXiv.1912.10725). URL: <https://arxiv.org/abs/1912.10725v2>.

*Commentary.*

For every 0 ≤ k ≤ n and prime p, the theorem gives an equivalence with both inverse laws from the (n−k) × k rectangle diagrams to the decorated partitions in equation (1.5), together with pointwise area preservation and the exact rational product-quotient identity.

At a transition from c to d, the decoration has height c−d and width s−c, and the weight adds its area and the offset (s−c)d. At zero remaining sum the upper rectangle survives as the final decoration of height c and width s−c. The inverse first reconstructs the tail, then undoes the local interleaving and Durfee cut.

Summing by partition gives the factor X^((s−c)d) times the Gaussian polynomial with upper index s−d and lower index s−c. The final pair is (c, 0), and all later zero pairs contribute one. Evaluation at p gives the quotient in Definition 1.6.

Page 6 identifies the purely combinatorial proof as missing. Schilling and Warnaar's earlier polynomial antecedent follows from their recurrence proof of the supernomial symmetry and their Durfee models. Publication priority for the explicit rectangle-to-decorated-chain map remains unresolved.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.PrintedPartition`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.paperBinomial`
- Truth anchor: `D5/S3/Combinatorics/Partitions/KumarEquationOneFive.result`
- Dependency: [D5/S3/Combinatorics/CylindricPartition/LiUncuRectangle](../CylindricPartition/LiUncuRectangle.md)
