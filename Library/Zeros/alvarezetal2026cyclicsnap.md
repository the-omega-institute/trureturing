---
bibkey: alvarezetal2026cyclicsnap
authors: Nicolas Jose Alvarez, Jiaxuan Chen, Anna Dietrich, Steven J. Miller, Uihyeon Lee, Max Weinreich, and Chenzixi Zhao
year: 2026
title: The dynamics of cyclic snap on polygons
doi: null
url: https://arxiv.org/abs/2611.37654v1
claim: Section 4(f) asks whether the cyclic-snap convergence factor increases with the number of vertices.
strata_touched:
  - D5/S3/Zeros/CyclicSnapMonotonicity
license: citation-only
triage: anchor
---

# Cyclic-snap convergence as the vertex count grows

## Verified locator

The first arXiv version, submitted 27 November 2026, gives the conjecture in
§4(f), PDF p. 11 (HTML item 6). Section 3, Lemma 3.2 gives the polynomial,
and the paragraph preceding Proposition 3.4 defines the convergence factor.
[Abstract](https://arxiv.org/abs/2611.37654v1) · [PDF p. 11](https://arxiv.org/pdf/2611.37654v1#page=11) · [§4(f)](https://arxiv.org/html/2611.37654v1#S4.I1.i6) · [Polynomial](https://arxiv.org/html/2611.37654v1#S3.Thmthm2) · [Convergence factor](https://arxiv.org/html/2611.37654v1#S3.Ex47)

## Source statement

> We suspect that the convergence rate $C_N$ increases in $N$, but we did not
> find a proof. Intuitively, it seems reasonable to guess that increasing the
> number of vertices causes more lag time for the convergence phenomenon to
> take effect.

For $N\ge3$, the paper's factor is
$P_N(z)=2z^{N-2}+\sum_{j=0}^{N-3}z^j$. Its $N-2$ complex roots
are the eigenvalues other than $1$ of the update matrix. The quantity $C_N$
is the maximum of their moduli. Section 3 proves $0<C_N<1$ and
$\lim_{N\to\infty}C_N=1$.

## Mathematical scope

The strict reading $C_N<C_{N+1}$ holds for all natural $N\ge3$.
The factor describes one update in the convergence of a generic polygon.
Comparing entire sweeps would require comparing $C_N^N$ with $C_{N+1}^{N+1}$.
