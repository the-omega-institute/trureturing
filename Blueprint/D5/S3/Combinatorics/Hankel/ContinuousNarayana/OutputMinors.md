# Finite Jacobi output matrices and their minors

## Abstract

Finite Jacobi output matrices factor into shifted bordered matrices, with minors given by a sum over chains of subsets.

Write O_M[a,h] = (J_{M+1}^a)[0,h], where J_{M+1} is the Jacobi matrix on vertices 0,…,M. All identities in this chapter allow arbitrary real edge weights b.

**Definition 1.1 (The bordered entries).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.borderedEntry`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.borderedEntry` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Border row 0 is the unit row at column 0. At every natural row i > 0, use Jacobi row i − 1 at the original column j. The diagonal entry of that Jacobi row is 1 + X, its upper entry is 1, and its lower entry is X·C(b(i − 1)), where C is the constant-polynomial embedding.

**Definition 1.2 (Finite bordered matrix).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.borderedMatrix`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.borderedMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The matrix T_n restricts the bordered entries to rows and columns 0,…,n + 1. The rows below the border are Jacobi rows 0,…,n.

**Definition 1.3 (Adjoin a leading identity entry).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.prependIdentity`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.prependIdentity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Send A to the block diagonal matrix diag(1,A) of dimension one greater. The map preserves matrix multiplication and the identity.

**Theorem 1.4 (The output transfer).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.outputMatrix_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.outputMatrix_succ` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every natural n, O_{n+1} = diag(1,O_n)·T_n. This is the finite output transfer of Zeng's Proposition 2.4. In the new last height the previous output row is zero because it takes at least one upward step per height.

**Definition 1.5 (Factor at position p).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.shiftedBordered`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.shiftedBordered` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For 0 ≤ p < M, the factor B_p on vertices 0,…,M is diag(I_{M−p−1},T_p), with zero mixed blocks.

**Theorem 1.6 (Ordered factorization of the output matrix).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.outputMatrix_eq_prod_shiftedBordered`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.outputMatrix_eq_prod_shiftedBordered` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every natural M, O_M is the product of B_p in order p = 0,…,M − 1. At M = 0 the empty product is the one-by-one identity.

**Definition 1.7 (Minor of increasing selections).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.matrixMinor`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.matrixMinor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For a square real polynomial matrix indexed by Fin d, take the determinant on the specified increasing row and column embeddings from Fin k. This includes k = 0.

**Definition 1.8 (Finite subset of given size).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.MinorIndex`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.MinorIndex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

A minor index of type MinorIndex(d,k) is a k-element subset of Fin d.

**Definition 1.9 (Increasing subset enumeration).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.embedding`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.embedding` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

MinorIndex.embedding enumerates the k-element subset in increasing order as an embedding Fin k into Fin d.

**Definition 1.10 (Product along one chain).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.chainTerm`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.chainTerm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For n + 1 factors B_0,…,B_n and endpoints S_0 = I, S_{n+1} = J, choose n intermediate k-element subsets S_1,…,S_n of Fin d. The chain term is the product of the minors B_p[S_p,S_{p+1}] for 0 ≤ p ≤ n, with each selection in increasing order.

**Theorem 1.11 (Output minor at M = 0).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.output_minor_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.output_minor_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Every pair of admissible increasing embeddings into Fin 1 selects the same indices. Every corresponding minor of O_0 equals one.

**Theorem 1.12 (Cauchy–Binet expansion of an output minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.output_minor_eq_chain_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.output_minor_eq_chain_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For M = n + 1, sum the chain term over all n independently chosen intermediate k-element subsets of {0,…,M}, with fixed endpoints I and J. Consecutive factors use the same increasing enumeration of their shared subset. For M = 1 there is one choice of an empty intermediate sequence and the summand is the single bordered minor.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.MinorIndex`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.borderedEntry`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.borderedMatrix`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.chainTerm`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.embedding`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.matrixMinor`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.outputMatrix_eq_prod_shiftedBordered`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.outputMatrix_succ`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.output_minor_eq_chain_sum`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.output_minor_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.prependIdentity`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/OutputMinors.shiftedBordered`
- Dependency: [D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization](MomentFactorization.md)
