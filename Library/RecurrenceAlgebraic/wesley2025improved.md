---
bibkey: wesley2025improved
authors: William J. Wesley
year: 2025
title: "Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences"
doi: 10.5281/zenodo.15091079
url: https://math.colgate.edu/~integers/z29/z29.pdf
claim: "The second conjunct of Conjecture 1 asserts n(AP_F, 4; 2) = infinity."
strata_touched:
  - D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance
license: citation-only
triage: anchor
---

# Wesley's four-term Fibonacci-gap conjecture

William J. Wesley, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*, INTEGERS 25 (2025), A29, gives the question in §4.3, Conjecture 1, p. 16. Its second conjunct is $n(AP_F,4;2)=\infty$. [Journal PDF](https://math.colgate.edu/~integers/z29/z29.pdf) · [DOI](https://doi.org/10.5281/zenodo.15091079)

Section 1, pp. 1–2, defines $n(AP_D,k;r)$ as the least positive $N$ such that every $r$-coloring of $\{1,\ldots,N\}$ contains a monochromatic $k$-term arithmetic progression with common difference in $D$. Section 2, p. 3, sets $F=\{1,2,3,5,8,\ldots\}$ with $F_1=F_2=1$. Thus the scoped conjunct asks for a two-coloring on each finite initial interval that avoids four terms of one color with a positive Fibonacci common difference.

The accompanying Lean statement uses one coloring for all positive integers. Restricting that same coloring to each $[1,N]$ gives the published finite-interval conclusion and includes the empty interval at $N=0$. [Lean source](../../D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.lean)

## Verified locator

DataCite confirms the DOI record title, *Improved Ramsey-Type Theorems for Fibonacci Numbers and Other Sequences*. The journal PDF locates Conjecture 1, second clause, in §4.3, p. 16, and the original definitions on pp. 1–3. Section 1, pp. 1–2, defines $n(AP_D,k;r)$, and §2, p. 3, defines $F$. [DOI 10.5281/zenodo.15091079](https://doi.org/10.5281/zenodo.15091079) · [Journal PDF](https://math.colgate.edu/~integers/z29/z29.pdf)
