---
bibkey: williams2026twoquestions
authors: Kada Williams
year: 2026
title: On Two Questions of Gray and Johnson
doi: null
url: https://arxiv.org/abs/2612.19418v1
claim: "Question 6 asks whether the balanced two-step probability region on the m-dimensional torus is the symmetric convex hull of the pairs (1 − r/(2m), (1 − r/(2m))²) arising from independent exact r-covers of the grid."
strata_touched:
  - D5/S0/Certificates/WilliamsTorusQuestionSixRefutation
license: citation-only
triage: anchor
---

# Kada Williams on two-step torus probabilities

## Verified locator

Kada Williams, *On Two Questions of Gray and Johnson*, arXiv:2612.19418v1, §5, p. 10, asks in Question 6 whether
$\mathcal P(\mathcal T^m)=\operatorname{SymConv}\langle(1-r/(2m),(1-r/(2m))^2)\mid\mathbb Z^m\text{ has an independent }r\text{-cover}\rangle$.
Williams's introduction and §4 specify exact multiplicity. A cover is independent, and each grid vertex outside it has exactly $r$ neighbors in it. The allowable indices include $r=0$. The symmetric convex hull includes both coordinate orders. [Versioned arXiv record](https://arxiv.org/abs/2612.19418v1) · [Question 6](https://arxiv.org/pdf/2612.19418v1#page=10) · [Williams §4](https://arxiv.org/pdf/2612.19418v1#page=7) · [Gray–Johnson §§2 and 5](https://arxiv.org/pdf/2307.06054v2)

Ron Gray and J. Robert Johnson, *Asymmetry of 2-step Transit Probabilities in 2-Coloured Regular Graphs*, define balance by equal color class sizes. Their probability starts uniformly in the specified color, takes two uniform neighbor steps and requires both arrivals to remain in that color. Their region uses approximation within every positive tolerance in both coordinates. The adjacency sentence in arXiv v2 §5 prints “mod $m$”. The side-length modulus follows Williams's coordinatewise quotient in §4 and gives the stated degree $2m$. Even sides at least four give simple, even-order tori. [Gray–Johnson §§1 and 5](https://arxiv.org/html/2307.06054v2#S5) · [Journal DOI](https://doi.org/10.1016/j.disc.2025.114645) · [Williams §4](https://arxiv.org/pdf/2612.19418v1#page=8)

Williams's Theorem 5 excludes $r=3$ at $m=4$ because $11$ divides $(8+3)/\gcd(8,3)$ and exceeds $1+8/3$. The Lean proof gives a direct exclusion using the dilation identities modulo 11 and 13. A balanced coloring on every positive side divisible by 60 realizes $(629/960,85/192)$. Its value under $L(x,y)=y-5x/4+3/8$ is $-1/768$, whereas all exact-cover generators and their swaps have nonnegative $L$. This refutes the proposed equality in dimension four. [Williams Theorem 5](https://arxiv.org/pdf/2612.19418v1#page=8) · [Blueprint](../../Blueprint/D5/S0/Certificates/WilliamsTorusQuestionSixRefutation.md) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/44788)
