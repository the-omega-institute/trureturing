---
bibkey: muwelker2026realrooted
authors: Lili Mu and Volkmar Welker
year: 2026
title: "On a question about real-rooted polynomials and f-polynomials of simplicial complexes"
doi: 10.1016/j.aam.2026.103041
url: https://arxiv.org/pdf/2503.24076v2#page=7
claim: "Conjecture 3.8 compares the coefficients of the recursive binomial decomposition of a real-rooted polynomial."
strata_touched:
  - D5/S3/Combinatorics/BinomialBases/BellSkanderaRankTwo
license: arXiv non-exclusive distribution license
triage: anchor
---

# Real-rooted polynomials and squarefree face counts

## Verified locator

Mu and Welker, *On a question about real-rooted polynomials and f-polynomials
of simplicial complexes*, arXiv:2503.24076v2, §3.2, pp. 6–7, define the
recursive binomial decomposition on p. 6 and state Conjecture 3.8 and
Proposition 3.9 on p. 7. The conjecture starts with a real-rooted polynomial
of degree $d$ with nonnegative integer coefficients and constant term one.
It asks for $h_i\le g_i$ for $1\le i\le d-1$ in $f(t)=g(t)+th(t)$,
with $g_i$ and $h_i$ given by the specified binomial shifts.
[ArXiv v2, p. 7](https://arxiv.org/pdf/2503.24076v2#page=7) ·
[Journal DOI](https://doi.org/10.1016/j.aam.2026.103041)

## Rank two and related results

Writing $c_j=[t^j]f(t)$, the input to the rank-two comparison is the pair
$(c_2,c_3)$. A colex segment of $c_2=\binom a2+b$ edges consists of a clique
on $a$ vertices and $b$ edges from the next vertex. Its triangles form the
initial colex segment of size $\binom a3+\binom b2$. If $c_3$ is at most this
size, deleting vertex 1 from the first $c_3$ triangles that contain it
injects into the edges that avoid vertex 1. These counts are exactly $h_2$
and $g_2$. Bell and Skandera use the triangle threshold as the rank-two
comparison in their Theorem 2.2 and ask for realization in Question 1.1
and Conjecture 4.1.
[Bell–Skandera](https://doi.org/10.1016/j.disc.2006.07.020)

Mu and Welker's Theorem 3.1 gives monotonicity of the real binomial
parameters. Theorem 3.4 gives realization under adjacent separation of
those parameters. Liu, Wang and Zhang's Proposition 6.4 proves the
coefficient comparisons for $(1+mt)^d$ with positive integral $m,d$.
[Mu–Welker, §3.1](https://arxiv.org/pdf/2503.24076v2#page=3) ·
[Liu–Wang–Zhang v3, Proposition 6.4](https://arxiv.org/pdf/2609.23694v3#page=12)

For the monic integer polynomial $X^df(-1/X)$, the trace of the $k$-th
power of its companion matrix is the $k$-th power sum $p_k$ of its roots
with multiplicity. The prime-index Dold congruence gives
$p_3\equiv p_1\pmod 3$. Here the degree-three Newton identity gives the
exact quotient used in the proof. [Byszewski–Graff–Ward, Definition 2.1
and Corollary 4.4](https://arxiv.org/pdf/2007.04031v4) ·
[Journal DOI](https://doi.org/10.1112/blms.12531)
