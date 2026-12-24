---
slug: cicerone-2026-kneser-high-fault-mutual
bibkey: cicerone2026faultvisibility
doi: 10.48550/arXiv.2612.20000
url: https://arxiv.org/abs/2612.20000v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Kneser/Transport
---

# The mutual maximum in Cicerone's high-fault Kneser range

## Problem

For every pair of natural numbers $n,r$ with $7\le n$ and $2r+3\le n$,
put $B=\binom{n-3}{2}$ and $k=B-1-r$. The mutual number is the
greatest size of a set $X$ of vertices of $K(n,2)$ such that every
distinct nonadjacent pair of vertices in $X$ has $k+1$ internally
disjoint shortest paths in the original graph whose internal vertices
lie outside $X$. The selected proposition gives that number by

$$
\mathrm{f}\mu^{(k)}(K(n,2))=
\begin{cases}
10 & r=1,\ n\in\lbrace 7,8,9\rbrace,\\
11 & r=2,\ n\in\lbrace 7,8,9\rbrace,\\
15 & r=3,\ n\in\lbrace 9,10,11,12\rbrace,\\
16 & (n,r)=(11,4),\\
n+r & \text{otherwise if }n\in\lbrace 2r+3,2r+4\rbrace,\\
n-1+r & \text{otherwise}.
\end{cases}
$$

[Definition 2.1](https://arxiv.org/html/2612.20000v1#S2) · [Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)

## Motivation

This strip lies within the mutual range $k\ge 1$, $7\le n\le 2k+5$ and
$k<B$ of Problem 1. Equation (23) gives $n-1$ at $r=0$. Table 3
and its caption give mutual values $11$ and $10$ at $n=7$ and
$r=2$ and $1$, respectively, together with the value $6$ at $r=0$.
These reported cases are included in the uniform statement. The
remaining mutual range of Problem 1 with $n<2r+3$ lies outside it.
[Problem 1](https://arxiv.org/html/2612.20000v1#Thmproblem1) · [Equation (23)](https://arxiv.org/html/2612.20000v1#S6.E23) · [Table 3](https://arxiv.org/html/2612.20000v1#S6.T3)

## Gap

Lemma 6.5 gives the active-triple criterion, Proposition 6.7 supplies
star and clique lower bounds, and Theorem 6.8 gives the mutual
maximum at $n\ge 2k+6$ for $k\ge 1$. The selected strip requires an
upper bound under the threshold-two triple condition and attaining
families at the two boundary orders and the finite exceptions.
[Lemma 6.5](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem5) · [Proposition 6.7](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem7) · [Theorem 6.8](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem8)

## Route

The two selected endpoints have union a triple and their usable middle
vertices are unselected pairs in its complement. Every triple containing
at least two selected pairs must leave at most $r$ selected pairs in the
complement. At a vertex of maximum degree $d\ge r+4$, every active
triple contains that vertex, so the residual edges form a matching.
For $d\le r+3$, counting pairs of neighbors that meet residual edges yields
the upper bound after a finite arithmetic reduction and a contradiction
in the surviving overfull configuration.

## Falsifier

A family larger than the stated value satisfying the threshold-two
condition would contradict the upper bound. For any proposed
attainment family, an active triple with more than $r$ selected
pairs in its complement would invalidate that witness.

## Evidence

`D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityMutual.mutual_source_exact`
gives the greatest attainable cardinality under the mutual shortest-path
predicate. It applies the threshold-two count in
`CiceroneHighFaultMutualCounting.mutual_exact`. Full stars with leaf
matchings attain the default values. Cliques on five or six ground
points, with an additional disjoint edge where required, attain the
exceptional values.

## Triage

Tier 1. The paired-neighbor incidence count and the saturated-neighborhood
argument close the upper bound for the selected mutual proposition.
[Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)

## ASSUMED-UNVERIFIED

Priority beyond the preregistration's bounded literature search remains
unverified. Direct Zenodo search was unavailable in that screen.
[Issue #45020](https://github.com/the-omega-institute/trureturing/issues/45020)
