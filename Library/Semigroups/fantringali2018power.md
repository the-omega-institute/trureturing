---
bibkey: fantringali2018power
authors: Yushuang Fan and Salvatore Tringali
year: 2018
title: "Power monoids: A bridge between factorization theory and arithmetic combinatorics"
doi: 10.1016/j.jalgebra.2018.07.010
url: https://arxiv.org/abs/1701.09152v6
claim: "Proposition 4.10 gives exactly two atom factorizations of the stated sumset in the reduced power monoid of the nonnegative integers, with length set {2, n + 1}."
strata_touched:
  - D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation.result
license: citation-only
triage: anchor
---

# Two lengths in a reduced power monoid

## Verified locator

Proposition 4.10 and its proof are on printed and PDF p. 30 of
arXiv:1701.09152v6, dated 2 July 2018. The journal record is *Journal of
Algebra* 512 (2018), pp. 252–294. The proposition numbering and statement
here are from the versioned preprint.
[Versioned abstract](https://arxiv.org/abs/1701.09152v6) ·
[Proposition 4.10](https://arxiv.org/pdf/1701.09152v6#page=30) ·
[Journal DOI](https://doi.org/10.1016/j.jalgebra.2018.07.010)

## Proposition 4.10 and its finite instance

The monoid consists of finite subsets of the nonnegative integers containing
zero, with Minkowski addition and unit \(\{0\}\). For \(n\ge2\), assume that
\(u_1,\ldots,u_{n+1}\) are positive integers, that
\(u_1+\cdots+u_n=u_{n+1}-u_n\), and that
\(2(u_1+\cdots+u_i)<u_{i+1}\) for \(1\le i<n\). Let \(U\) be the sum of the
\(n+1\) two-point sets \(\{0,u_i\}\), and let \(A\) be the set of subset sums
of the first \(n-1\) values. The proposition proves that
\(B=A\cup(A+u_{n+1})\cup\{u_1+\cdots+u_n\}\) is an atom and that the two
factorizations of \(U\), up to factor order, are \(\{0,u_n\}+B\) and the
original sum of the \(n+1\) two-point sets. The exact length set is
\(\{2,n+1\}\). [Proposition 4.10](https://arxiv.org/pdf/1701.09152v6#page=30)

For \(n=3\) and \((u_1,u_2,u_3,u_4)=(1,3,9,22)\), the equality is
\(13=22-9\) and the strict inequalities are \(2<3\) and \(8<9\). This gives
\(A=\{0,1,3,4\}\), \(B=\{0,1,3,4,13,22,23,25,26\}\), and
\(U=\{0,1,3,4,9,10,12,13,22,23,25,26,31,32,34,35\}\), with lengths
\(\{2,4\}\). The repository proof verifies these finite lengths in Lean and
transfers them to a normalized ideal by adding the tail from 71 onward.
