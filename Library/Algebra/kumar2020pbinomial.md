---
bibkey: kumar2020pbinomial
authors: C. P. Anil Kumar
year: 2020
title: A Combinatorial Identity for the p-Binomial Coefficient Based on Abelian Groups
doi: 10.48550/arXiv.1912.10725
url: https://arxiv.org/abs/1912.10725v2
claim: "Theorem 1.10 gives (1.5). The following discussion identifies a purely combinatorial proof as missing and describes the paper's proof by counting finite abelian groups."
strata_touched:
  - D5/S3/Combinatorics/Partitions/KumarEquationOneFive.paperBinomial
  - D5/S3/Combinatorics/Partitions/KumarEquationOneFive.PrintedPartition
  - D5/S3/Combinatorics/Partitions/KumarEquationOneFive.result
license: citation-only
triage: anchor
---

# Kumar's Gaussian binomial identity and proof-method question

## Verified locator

DOI `10.48550/arXiv.1912.10725`. The version used here is [arXiv:1912.10725v2](https://arxiv.org/abs/1912.10725v2).

Definition 1.6 on printed p. 3 gives the product quotient and the conventions at lower index zero and above the upper index. Remark 1.7 on pp. 3–4 gives the Ferrers area interpretation. Theorem 1.10 and (1.5) on p. 5 sum over partitions of $n+1$ with first part $k+1$ for $0\le k\le n$. The factors use the zero padding specified immediately below (1.5). The paragraph immediately above §1.2 on p. 6 states “A purely combinatorial proof of this identity is not known” and describes the group-counting method. The proof of Theorem 1.10 appears on printed p. 15. [Definition 1.6](https://arxiv.org/pdf/1912.10725v2#page=3) · [Equation (1.5)](https://arxiv.org/pdf/1912.10725v2#page=5) · [Proof-method question](https://arxiv.org/pdf/1912.10725v2#page=6) · [Original proof](https://arxiv.org/pdf/1912.10725v2#page=15)

## Earlier polynomial identity

With $s=k+1$, $r=n-k$, $N\ge\max(1,r)$ and $L=s e_N$, Schilling and Warnaar's (2.9) at charge $Ns/2-r$ has the same summands as (1.5). Put $j_i=s-\lambda_{i+1}$ for $1\le i\le N$, and $j_{N+1}=s$. The Gaussian product is $\prod_i {j_{i+1}\brack j_i}_q$, and its exponent is $\sum_{i=1}^{N-1}j_i(s-j_{i+1})$. At the opposite charge §3.3 gives the successive-Durfee-rectangle model. For $L=s e_N$, the block heights sum to $r$, and each nonempty block of height $j_i$ has row lengths at most $s-j_i\le s-1$. The blocks of a padded diagram are recovered by peeling the bottom Durfee block and subtracting its core width from the upper rows. Lemma 2.2 identifies the two charges by a recurrence argument, giving the earlier polynomial identity. The bounded comparison with the pinned v2 leaves publication priority for the explicit rectangle-to-decorated-chain bijection unresolved. [Schilling–Warnaar (2.9)](https://arxiv.org/pdf/q-alg/9701007v2#page=4) · [Lemma 2.2](https://arxiv.org/pdf/q-alg/9701007v2#page=6) · [Proof of Lemma 2.2](https://arxiv.org/pdf/q-alg/9701007v2#page=8) · [§3.3](https://arxiv.org/pdf/q-alg/9701007v2#page=17) · [Journal DOI](https://doi.org/10.1023/A:1009780810189)
