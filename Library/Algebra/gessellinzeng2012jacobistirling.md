---
bibkey: gessellinzeng2012jacobistirling
authors: Ira M. Gessel, Zhicong Lin, and Jiang Zeng
year: 2012
title: "Jacobi–Stirling polynomials and P-partitions"
doi: 10.48550/arXiv.1201.0622
url: https://arxiv.org/abs/1201.0622v2
claim: "Conjecture 15 asks for real-rootedness of every aggregate Jacobi–Stirling descent polynomial with a fixed number of deleted barred letters."
strata_touched:
  - D5/S3/Analytic/RealRootedCoefficientNewton
license: citation-only
triage: anchor
---

## Verified locator

DOI 10.48550/arXiv.1201.0622 and [arXiv:1201.0622v2](https://arxiv.org/abs/1201.0622v2). Conjecture 15 appears on page 17.

## The aggregate conjecture

Let $A_{k,S}(x)$ count descents of Jacobi–Stirling permutations after
deleting the barred letters indexed by $S$. Conjecture 15 asks
whether every aggregate $\sum_{|S|=i}A_{k,S}(x)$ has only real
roots. The generating-function numerator in the source has an
extra common factor $x$. Ma and Wang prove the families with
$i=1,2,3,k-2,k-1$. The endpoint cases $i=0,k$ are known.
The uniform middle range $4\le i\le k-3$ remains open.

[Original Conjecture 15](https://arxiv.org/pdf/1201.0622v2) · [Ma–Wang Theorem 2 and Corollary 2](https://arxiv.org/html/2610.03111v1)

## Ordered roots and a weighted counterexample

Moving a barred deletion earlier increases every ordered root
of the corresponding individual polynomial. Thus the first and
last deletion patterns determine whether all polynomials with
the same deletion count have a common interlacer. At $(k,i)=(13,7)$
the extreme polynomials $f,g$ have respectively one and three
roots below $-87/10$. The degree-eighteen polynomial $f+200g$
has sixteen real roots. Exact Sturm computations also give
eighteen real roots for the equal-weight aggregate $A_{13,7}$.
The ordered-root proof and the exact counterexample were checked
independently and are registered for formalization.

[Proof, exact replay, and formalization scope](https://github.com/the-omega-institute/trureturing-requests/issues/1462)
