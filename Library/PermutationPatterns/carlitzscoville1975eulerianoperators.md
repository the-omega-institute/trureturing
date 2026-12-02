---
bibkey: carlitzscoville1975eulerianoperators
authors: L. Carlitz, Richard Scoville
year: 1975
title: "Eulerian Numbers and Operators"
doi: 10.1080/00150517.1975.12430692
url: https://www.fq.math.ca/Scanned/13-1/carlitz.pdf
claim: "The generalized Eulerian generating function gives every excedance-matrix entry by refining rises and falls by left and right upper records."
strata_touched: []
license: citation-only
triage: anchor
---

# Carlitz and Scoville's generalized Eulerian polynomials

Carlitz and Scoville, *The Fibonacci Quarterly* 13(1), 71–83, define $A(m,n;X,Y)$ by the exponential generating function in (1.7)–(1.8) with normalization $(m+n)!$. Equation (1.9) gives the recurrence

```math
A(m,n;X,Y)=(m+Y)A(m,n-1;X,Y)+(n+X)A(m-1,n;X,Y),
```

with $A(0,0;X,Y)=1$ and negative indices zero. Equation (1.12) and §7 identify the coefficient of $X^iY^j$ as the count of permutations on $m+n+1$ elements with $m$ internal rises, $n$ internal falls, $i+1$ left-to-right maxima and $j+1$ right-to-left maxima. The paper includes a conventional rise at the left and fall at the right. [Journal record](https://doi.org/10.1080/00150517.1975.12430692) · [Full text, p. 72](https://www.fq.math.ca/Scanned/13-1/carlitz.pdf#page=2)

With $H=\sum_{p,q\ge1}u^pv^q/(p+q)!$, the identity $v e^u-u e^v=(v-u)(1-H)$ follows by grouping homogeneous degrees and factoring $v-u$. Thus their $F=(e^u-e^v)/(u e^v-v e^u)$ satisfies $1+uF=e^u/(1-H)$ and $1+vF=e^v/(1-H)$ as formal series. The product $(1+uF)^X(1+vF)^Y$ is exactly the generating function of the ordered symbols of $E(m,n)$ from the excedance algebra. Equation (1.13) acts by derivatives in $u,v$. The excedance construction acts by unit forward differences in $X,Y$. [Excedance matrix proof and full parameter correspondence](../../Problems/ehrenborg-happ-hedmark-hettle-2017-excedance-matrix-differences.md)

The earlier paper *Generalized Eulerian Numbers: Combinatorial Applications*, *J. Reine Angew. Math.* 265, 110–137 (1974), is credited for the same generating function with total-degree time by Dong, Lin and Pan, who cite its Theorem 9 in (1.3)–(1.4). The 1975 equations and the later attribution supply the text for this comparison. [1974 journal record](https://doi.org/10.1515/crll.1974.265.110) · [Dong, Lin and Pan](https://doi.org/10.1007/s11139-024-00939-x) · [Equations (1.3)–(1.4)](https://arxiv.org/pdf/2404.09777#page=2)
