---
bibkey: zhao2025zeros
authors: Kevin Zhao
year: 2025
title: On zero-sum subsequences in a finite abelian group of length not exceeding a given number
doi: 10.48550/arXiv.2506.21383
url: https://arxiv.org/abs/2506.21383v1
claim: 'Conjecture 6.2 asserts a two-case bound for s_{<=D(G)-k}(G) when r(G) >= 2 and D(G)=D*(G), with k positive and D(G)-k in [exp(G),D(G)].'
strata_touched:
  - D5/S3/FiniteGroups/SubsetProducts/ZhaoGolayRefutation
license: citation-only
triage: anchor
---
# Zhao Conjecture 6.2

Kevin Zhao, *On zero-sum subsequences in a finite abelian group of length not exceeding a given number*, arXiv:2506.21383v1, Conjecture 6.2, PDF page 27.

## Source statement

> Let $G$ be a finite abelian group with $r(G) \geq 2$ and $D(G)=D^*(G)$.
> Let $k$ be a positive integer with $D(G)-k \in [\exp(G),D(G)]$.
> If $D(G)-k \geq (D(G)+1)/2$, then $s_{\leq D(G)-k}(G) \leq D(G)+k$.
> If $D(G)-k < (D(G)+1)/2$, then $s_{\leq D(G)-k}(G) > D(G)+k$.

Page 1 defines $D(G)$ as the least positive length that forces a nonempty
zero-sum subsequence and sets $D^*(G)=1+\sum_i(n_i-1)$ for the invariant
factors $1<n_1\mid\cdots\mid n_r$. The abstract defines $s_{\leq u}(G)$ as
the least length that forces a nonempty zero-sum subsequence of length at most $u$.

The remark after Theorem 1.11 on page 4 records $D(C_2^4)=5$ and
$s_{\leq3}(C_2^4)=9$. At $k=2$, this is a separate counterexample to the
printed upper bound of 7 at equality.

## Formal scope

The first implication fails at $k=6$ in the quotient of nineteen-coordinate
binary words by a seven-dimensional shortened extended Golay subcode.
The quotient has $D(G)=D^*(G)=13$ and $\exp(G)=2$. Its nineteen coordinate
classes have no nonempty zero-sum subsequence of length at most seven.
The result concerns the statement printed in arXiv v1.

[Versioned PDF](https://arxiv.org/pdf/2506.21383v1)
