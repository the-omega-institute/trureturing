---
slug: liu-dai-2026-rational-turan-exponents
bibkey: liudai2026turanexponents
doi: 10.48550/arXiv.2611.07290
url: https://arxiv.org/html/2611.07290v1
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation
---

# Liu–Dai Conjecture 5.1 on rational Turán exponents

## Problem

> For every integer $k\geq 3$ and every rational $r\in[1,k/2]$, there exists a
> $k$-uniform hypergraph $F$ such that
> $\operatorname{ex}_k(n,F)=\Theta(n^{k-r})$.

The forbidden hypergraph is a single finite simple hypergraph. A copy injects
its whole vertex set, including isolates, into the host and sends each edge
to a host edge. The host has exactly $n$ vertices. Both asymptotic bounds use
positive constants and hold at every integer beyond a common threshold.
[Conjecture 5.1](https://arxiv.org/html/2611.07290v1#S5.Thmtheorem1)

## Motivation

The inclusive rational endpoint gives $k=3$ and $r=3/2$. It asks for one
forbidden triple system with Turán growth of order $n^{3/2}$.

## Gap

The literature establishes the singleton-core sunflower bound and the
quadratic order for a forbidden pair of triples sharing two vertices.
The [literature note](../Library/Analysis/liudai2026turanexponents.md)
identifies the sources.

## Route

For an edgeless forbidden hypergraph and $n\geq |V(F)|$, the extremal count
is the empty maximum, zero. For a single forbidden edge it is also zero,
since any host edge extends to a copy. For a nonempty forbidden triple
system with no common vertex, the host on three parts of size $q$ with
triples $\{(0,0),(1,i),(2,j)\}$ is free. When the forbidden system has
two distinct edges sharing a pair, the cyclic host with triples
$\{(0,i),(1,j),(2,i+j)\}$ is free. In that host any pair determines its
unique possible edge. Each construction has $q^2$ edges on $3q$ vertices.

In the remaining case all edges share a center and the pairs left after
erasing it are disjoint. A matching of $t=|E(F)|$ pairs in a host link
would embed those pairs and the center. The injection extends over the
isolates when $n\geq|V(F)|$. The endpoints of a largest matching in each
link yield covers of size at most $2(t-1)$. In each host triple, every
vertex has an arc to another vertex in the triple chosen from its cover.
There is a directed two-step path through all three vertices, and its
vertices recover the triple. The resulting upper bound is
$n[2(t-1)]^2$.

## Falsifier

An $F$ with the stated endpoint growth, or an edge-count, freeness or
embedding failure in the above constructions with the given hypotheses,
would invalidate the refutation.

## Evidence

The Lean declaration `result : ¬ claim` specializes the universally
quantified claim at the rational endpoint and excludes the eventual
two-sided inequalities by the two bounds above. The real-power comparison
uses the identity $(n^{3/2})^2=n^3$ for natural $n$.

## Triage

**Refuted at `(k,r) = (3,3/2)`.** One fixed forbidden finite simple triple
system cannot have Turán growth of order $n^{3/2}$. The empty and one-edge
systems have eventual count zero. A common center with pairwise disjoint
petals forces an eventual linear upper bound by the link-matching cover
and directed path count. The absence of a common center or the presence
of two edges sharing a pair gives a quadratic lower bound on orders $3q$.
The exact result GID is
`D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.result`.

**Proved in the source.** Liu–Dai Theorem 1.2 establishes every rational
$0\leq r\leq1$ for every integer $k\geq2$, including $r=1$ for all the
conjecture's $k\geq3$. The endpoint refutation therefore removes
$(3,3/2)$ from the proposed extension. The concluding remark's
Proposition 1.3 lower bound remains compatible with the desired exponent
throughout the conjectured interval and does not supply existence there.
[Theorem 1.2](https://arxiv.org/html/2611.07290v1#S1.Thmtheorem2) ·
[Concluding remark](https://arxiv.org/html/2611.07290v1#S5)

**Unresolved in this review.** Removing $(3,3/2)$ leaves a distinct
existence question for rational $1<r\leq k/2$ and integer $k\geq3$.
The refutation settles no other pair in that range. For odd $k$, the
paper's adjacent question $k/2<r\leq\lceil k/2\rceil$ lies outside
Conjecture 5.1 and remains outside this settlement.

## ASSUMED-UNVERIFIED

The bounded search in #40823 covered arXiv, project registrations and
issues or PRs, publisher and citation records, and the cited component
bounds. MathDB returned HTTP 403. In those sources the reviewers found
no explicit settlement of Conjecture 5.1. Duke–Erdős and Chung–Frankl
establish the sunflower order. Brown–Erdős–Sós and Liu–Dai Lemma 4.1
supply the shared-pair quadratic order or lower bound. Bradač–Bucić–Sudakov
use link covers and bounded extensions, and Cheng–Gerbner–Hama Karim–Zhou
record the linear bound for the suspension of a fixed matching. Priority
for the precise directed-path count and coefficient or for applying
the case split to Conjecture 5.1 is unverified. The supplied proof
input predates preregistration, and its earlier derivation time is
unverified.
[Preregistration #40823](https://github.com/the-omega-institute/trureturing/issues/40823) ·
[Literature note](../Library/Analysis/liudai2026turanexponents.md)
