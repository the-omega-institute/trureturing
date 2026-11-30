---
slug: sikora-2026-alon-tarsi-extremal
bibkey: sikora2026alon
doi: null
url: https://arxiv.org/html/2611.37757v1#S9.Thmtheorem2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiExtremal.sikora_question_9_3
---

# The balanced complete bipartite graph attains Sikora's extremal threshold

## Problem

The question appears as Question 9.3 in Witold Sikora's *An Alon–Tarsi
analogue of Ohba's theorem*, arXiv:2611.37757v1.

> By Corollary 5.5, $n^{2}/8-n/2\leq F(n)\leq n^{2}/8$. Is
> $F(n)=f(K_{\lceil n/2\rceil,\lfloor n/2\rfloor})$ for all $n$, that
> is, is the balanced complete bipartite graph exactly extremal?

[Question 9.3](https://arxiv.org/html/2611.37757v1#S9.Thmtheorem3)

The source takes graphs to be finite, simple and nonempty, including
disconnected graphs. The join $G\vee K_k$ adds $k$ new pairwise adjacent
vertices, each adjacent to every vertex of $G$. The source defines
$f(G)$ as the least $k\geq0$ for which
$\operatorname{AT}(G\vee K_k)=\chi(G)+k$ and
$F(n)=\max\{f(G):|V(G)|=n\}$.
[Graph conventions and definition of $f$](https://arxiv.org/html/2611.37757v1#S1)
[Definition of $F$](https://arxiv.org/html/2611.37757v1#S5.SSx2)

### Statement echo and clause correspondence

For each $n\geq1$, the closed theorem quantifies over every finite
vertex type $V$ and every simple graph $G$ on $V$ with $|V|=n$. It
gives a least successful $k$ with $k\leq\lfloor(n-2)^2/8\rfloor$ and
proves that the complete bipartite graph with part sizes
$\lfloor n/2\rfloor$ and $\lceil n/2\rceil$ has exactly $n$ vertices
and least successful $k$ equal to that bound. Both parts are nonempty
for $n\geq2$. At $n=1$, the balanced graph has one empty part and
least successful clique size zero. Together the two clauses give the maximum $F(n)$ and
exhibit a graph attaining it. For one vertex, every graph is edgeless
and the join with the empty clique has chromatic and Alon–Tarsi numbers
both equal to one. Thus $F(1)=0$. The balanced construction has parts
of sizes zero and one and is the same one-vertex graph.

A graph polynomial has one difference $x_u-x_v$ for each oriented
edge. Its integer coefficient support is independent of the chosen
vertex order, since reversing an edge multiplies the polynomial by
$-1$. The Alon–Tarsi number is the least $d$ for which a nonzero
coefficient has every exponent strictly below $d$. The predicate
`Success G k` expresses the actual Alon–Tarsi equality for the join.
Writing $r=\chi(G)$, the equality is equivalent to a nonzero
coefficient with every exponent at most $r+k-1$, using
$\chi(G\vee K_k)=r+k$ and $\chi\leq\operatorname{AT}$.
[Graph polynomial and chromatic lower bound](https://arxiv.org/html/2611.37757v1#S1)

## Motivation

An exact bound in terms of the vertex count determines the worst
possible number of universal vertices needed for the join to reach
Alon–Tarsi equality.

## Gap

For $n\geq2$, Corollary 5.5 bounds $F(n)$ below by the balanced
bipartite value and above by $\lfloor n^2/8\rfloor$. Theorem 1.4 gives
the candidate's value as
$\lfloor(\lfloor n/2\rfloor-1)(\lceil n/2\rceil-1)/2\rfloor$ from its
circuit rank. The remaining inequality is the upper bound by that
same value for every $n$-vertex graph.
[Corollary 5.5](https://arxiv.org/html/2611.37757v1#S5.Thmtheorem5)
[Theorem 1.4](https://arxiv.org/html/2611.37757v1#S1.Thmtheorem4)

## Route

For a complete multipartite graph with $q$ nonempty parts of sizes
$m_i$, the finite-grid argument transfers existence of a nonzero
coefficient at cap $q-1$ in both directions between its graph
polynomial and the collapsed polynomial with pair exponents
$\mu_{ij}=(m_i-1)(m_j-1)+1$. Monomial padding moves the coefficient
test to the constant exponent $q-1$ in every variable. The padded
total-degree bounds are $(q-1)\sum_i m_i$ on the vertex side and
$(q-1)q$ on the part side. On a common palette of $q$ rational nodes,
the surviving vertex assignments are proper colourings, constant on
each part and bijective from parts to palette. Cancelling their
Lagrange denominators gives the collapsed sum up to a nonzero sign.
The embedding of integer coefficients into the rationals preserves
nonvanishing. [Quantitative Combinatorial Nullstellensatz](https://arxiv.org/html/2611.37757v1#S2.Thmtheorem2)

For the upper bound, take an optimal $r$-colouring of $G$ with class
sizes $m_i$ and put $a_i=m_i-1$. The collapsed polynomial divides the
square of the edge polynomial with pair multiplicities
$1+\lfloor a_i a_j/2\rfloor$. At the incident degree vector of this
edge polynomial, the coefficient of the square is a common sign
times a positive sum of squares. Passing to the divisor gives a
nonzero coefficient with exponent at class $i$ at most

$$
r-1+\sum_{j\ne i}\left\lfloor\frac{a_i a_j}{2}\right\rfloor.
$$

For $r\geq2$, put $A=\sum_i a_i=n-r$. Then
$2\sum_{j\ne i}\lfloor a_i a_j/2\rfloor\leq a_i(A-a_i)$ and
$4a_i(A-a_i)\leq A^2$. The sum of floors is at most
$\lfloor(n-r)^2/8\rfloor\leq\lfloor(n-2)^2/8\rfloor$.
With $k=\lfloor(n-2)^2/8\rfloor$, adding the $k$ singleton classes of
the clique preserves the nonzero coefficient by assigning them
exponents $r,r+1,\ldots,r+k-1$, within the join cap. The multipartite
transfer and spanning-subgraph divisibility give a nonzero
coefficient at that cap for $G\vee K_k$. If $r=1$, the graph is
edgeless and $k=0$ already succeeds. In both cases a successful $k$
exists and its least value is bounded as claimed.

For $n\geq2$, the balanced graph has chromatic number two,
and its join with $K_k$ is complete multipartite with $k$ additional
singleton parts. In the collapse, the factor between the two
original parts has degree
$\mu=(\lfloor n/2\rfloor-1)(\lceil n/2\rceil-1)+1$ in their two
variables. For $k<\lfloor(n-2)^2/8\rfloor$, $2(k+1)<\mu$ by
$\lfloor(\mu-1)/2\rfloor=\lfloor(n-2)^2/8\rfloor$. Every monomial
of that factor exceeds cap $k+1$ in at least one of those variables,
so the collapse has no supported coefficient under the cap. The
reverse transfer rules out success for the joined balanced graph
at every such $k$.

## Falsifier

An $n$-vertex graph with no successful clique size at or below
$\lfloor(n-2)^2/8\rfloor$, or a balanced $n$-vertex graph with a
successful size strictly below that value, would contradict the
corresponding theorem clause for $n\geq1$.

## Evidence

The Scribe resolution targets
`D5/S3/Combinatorics/Graph/Coloring/SikoraAlonTarsiExtremal.sikora_question_9_3`.
The source identity is held by the Library note
`D5/L/Algebra/sikora2026alon`.
[Library note](../Library/Algebra/sikora2026alon.md)
[Issue #36411](https://github.com/the-omega-institute/trureturing/issues/36411)

## Triage

**Proved** for $n\geq1$. The exact maximum is
$F(n)=\lfloor(n-2)^2/8\rfloor$, attained by
$K_{\lceil n/2\rceil,\lfloor n/2\rfloor}$. For $n=1$, the
one-vertex argument above gives the same extremality conclusion.

## ASSUMED-UNVERIFIED

Priority and the existence of independent settlements outside the
cited sources are unverified.
