---
bibkey: sikora2026alon
authors: Witold Sikora
year: 2026
title: An Alon–Tarsi Analogue Of Ohba's Theorem
doi: null
url: https://arxiv.org/html/2611.37757v1
claim: Question 9.2 asks whether the clipped collapse predicts the Alon–Tarsi join threshold to within a bound depending only on the chromatic number. Question 9.3 asks whether the balanced complete bipartite graph attains the maximum Alon–Tarsi join threshold. Question 9.5 asks whether the paint threshold of the balanced complete bipartite join grows linearly in the side size.
strata_touched:
  - D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiExtremal
  - D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiGapRefutation
  - D5/S3/Combinatorics/Graph/Coloring/PaintThreshold
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Algebra/sikora2026alon -->

# An Alon–Tarsi analogue of Ohba's theorem

## Verified locator

[Article on arXiv](https://arxiv.org/html/2611.37757v1)

### Verified locator for Question 9.2

[Question 9.2 of arXiv:2611.37757v1](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2)
asks whether $|f(G)-\max_\pi(\operatorname{AT}(M_\pi)-\chi)|$ is bounded by a
function of $\chi$. The input is a nonempty finite simple graph, with
disconnected graphs allowed. Here $\chi=\chi(G)$ and $f(G)$ is the least
$k\ge 0$ for which $\operatorname{AT}(G\vee K_k)=\chi+k$. Theorem 1.1
guarantees that this least value exists.
[Definition of $f$ and Theorem 1.1](https://arxiv.org/html/2611.37757v1#S1.Thmtheorem1)

Each $\pi$ is a partition into exactly $\chi$ nonempty independent classes.
For classes $V_i,V_j$, the multiplicity in Question 9.2 is
$\max(1,e(V_i,V_j)-|V_i|-|V_j|+2)$. The Alon–Tarsi number is the least $d$
for which the product of oriented edge differences has a nonzero coefficient
with every exponent less than $d$. Reversing an edge negates all coefficient
values and therefore preserves the set of monomials with nonzero coefficients.
[Formula (1.1)](https://arxiv.org/html/2611.37757v1#S1.E1) ·
[Polynomial conventions](https://arxiv.org/html/2611.37757v1#S2)

For $G=K_{m,m}\sqcup m^2K_1$ with $m\ge1$, every proper two-colouring puts
all $m^2$ edges across its classes. Their sizes sum to $2m+m^2$, so the
clipped multiplicity is one. The two-vertex collapse has
$\operatorname{AT}(M_\pi)=2$ for every $\pi$. Theorem 1.4 gives the exact
threshold $f(G)=\lfloor(m-1)^2/2\rfloor$. The complete bipartite component
has circuit rank $m^2-2m+1$ and each isolated vertex has circuit rank zero.
[Theorem 1.4](https://arxiv.org/html/2611.37757v1#S1.Thmtheorem4)

### Verified locator for Question 9.3

[Question 9.3 of arXiv:2611.37757v1](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem3)
asks whether $F(n)=f(K_{\lceil n/2\rceil,\lfloor n/2\rfloor})$ for all $n$,
where $F(n)$ is the maximum of $f(G)$ over graphs with $n$ vertices.

### Verified locator for Question 9.5

For a positive side size $m$, Question 9.5 asks for the order of the least
nonnegative $k$ such that the paint number of the balanced complete bipartite
graph joined with a $k$-clique is $k+2$. The question states the prior bound
$\lfloor(m-1)^2/2\rfloor$ from Theorem 1.1 and asks whether the order is
linear. [Question 9.5 of arXiv:2611.37757v1](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem5)
The same question appears in v2. [Question 9.5 of arXiv:2611.37757v2](https://arxiv.org/html/2611.37757v2#S9.Thmtheorem5)
