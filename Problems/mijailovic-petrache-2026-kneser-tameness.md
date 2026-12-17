---
slug: mijailovic-petrache-2026-kneser-tameness
bibkey: mijailovicpetrache2026curvaturecounting
doi: 10.48550/arXiv.2612.06772
url: https://arxiv.org/html/2612.06772v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/TokenGraphLaplacianRadiusRefutation
---

# Tameness and strong tameness of Kneser graphs

## Problem

Víctor Mijailovic and Mircea Petrache ask in Question 9.1 of *Lin–Lu–Yau
Curvature by Counting: Closed Formulas at Pairs of Vertices*,

> For which $n$ and $k$ with $2k+1\leq n\leq 3k-2$ is the Kneser graph
> $K(n,k)$ tame, or strongly tame, at every pair?

The vertices are all $k$-element subsets of $\operatorname{Fin}(n)$, with
disjointness as adjacency. Each classification quantifies over every
distinct pair $A,B$, including disjoint pairs. Set $r=n-2k$. Both properties
hold exactly when $r=1$, or when $r=2$ and $k\not\equiv3\pmod4$.
[Question 9.1](https://arxiv.org/html/2612.06772v1#S9.Thmthm1)

## Motivation

Both token graphs and Kneser graphs have fixed-cardinality subset vertices
with different adjacency relations. The frozen token-graph result provides
a precedent for reasoning about an actual graph on subsets. Here the
quantity controlling the layers is the overlap of two subsets, and the
transport conditions reduce to three perfect matchings.

## Gap

Section 9 gives individual examples with different outcomes in the
range $2k+1\le n\le3k-2$, including strongly tame odd graphs and graphs
with a non-tame pair. Question 9.1 asks for the parameter classification
across that interval. [Question 9.1](https://arxiv.org/html/2612.06772v1#S9.Thmthm1) ·
[Preregistration #42327](https://github.com/the-omega-institute/trureturing/issues/42327)

## Route

Write $s=|A\cap B|$ and $h=k-s$. A neighbor of $A$ in class $i$ omits $i$
elements of $B\setminus A$ and chooses $s+i$ outside $A\cup B$. The class
size is $\binom{h}{i}\binom{s+r}{s+i}$. For a fixed neighbor in class $i$
and a feasible opposite class $j$, the attainable intersections are exactly the
integers from $\max(0,s+i+j-r)$ through $s+\min(i,j)$. The shortest-walk
formula converts these endpoints to the least distance between classes.
The arithmetic edge tests use that minimum after proving the target
distance is a lower bound throughout the candidate classes.

The layer graphs have tagged opposite sides and edges at exactly
$d-1,d,d+1$, where $d=\operatorname{dist}(A,B)$. Layer zero uses the full
opposite plus set. Layer one excludes layer zero on both sides before
testing distance $d+1$. In the positive cases, a same-index witness in every
active class gives perfect matchings using stabilizer transitivity, equal
opposite class sizes and Hall's theorem, as in the block criterion of
Lemma 7.3. Every mixed star–plus pair at
distance $d$ has a zero-layer endpoint. Thus minimum covers of the minus
and one layer graphs meet every mixed pair with both endpoints outside
their respective zero layers, as required by Definition 5.3.
[Layers](https://arxiv.org/html/2612.06772v1#S3) ·
[Lemma 7.3](https://arxiv.org/html/2612.06772v1#S7.Thmthm3) ·
[Definition 5.3](https://arxiv.org/html/2612.06772v1#S5.Thmthm3)

At width two, the exceptional overlap is $s$ odd and $h=s+1$, possible
exactly when $k\equiv3\pmod4$. Every edge from class 1 of the minus layer
then lands in the smaller opposite class 0. At width $r\ge3$, choose
disjoint centers. Every edge from class $r-1$ of the zero layer lands in
the smaller opposite class 1. Each smaller opposite class gives a Hall
deficit and excludes tameness at the constructed distinct pair.

## Falsifier

Within $2k+1\le n\le 3k-2$, a pair failing the matching or minimum-cover
condition at an admitted parameter would contradict the positive direction.
A parameter in the excluded range at which every distinct pair is tame
would contradict the corresponding Hall deficit.

## Evidence

The two members of the Scribe resolution are
`D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceTame_iff` and
`D5/S3/Combinatorics/Graph/Kneser/Transport.kneser_sourceStronglyTame_iff`.
Their left sides quantify over all distinct pairs of actual Kneser
vertices and use `SourceTameAt` and `SourceStronglyTameAt`.

`SourceTameAt` uses Definition 4.2 with nonnegative real weights extended
by zero off the layer edges. On each layer, either the left marginals
equal the reciprocal degree at the left center and the right marginals
are bounded below by the reciprocal degree at the right center, or the
right marginals are exact and the left marginals are bounded below.
Definition 5.1 also requires balanced layer sizes and equal degrees.
`layerEdge_iff_dist_offset` identifies layer adjacency with the signed
distance offsets for distinct reachable centers.

Lean proves the equivalence in Lemma 5.2 for distinct reachable vertices
of any finite simple graph. Reachability gives positive degree at the
left center. Equal degrees and balanced sizes force the lower-bound
marginals to be exact by equality of total mass. The weight sent by any
subset of the left layer then gives Hall's inequality. Conversely a
perfect matching balances the layer sizes and supplies a plan with mass
equal to the reciprocal degree on each matched edge.
`SourceStronglyTameAt` adds the minimum covers of Definition 5.3 and the
requirement that their tagged union meet every eligible mixed pair.
The two transport classifications apply these equivalences at the
reachable Kneser pairs and use `Tameness.kneser_tame_iff` and
`Tameness.kneser_stronglyTame_iff` for the matching classifications.
[Definition 4.2](https://arxiv.org/html/2612.06772v1#S4.Thmthm2) ·
[Definition 5.1](https://arxiv.org/html/2612.06772v1#S5.Thmthm1) ·
[Lemma 5.2](https://arxiv.org/html/2612.06772v1#S5.Thmthm2) ·
[Definition 5.3](https://arxiv.org/html/2612.06772v1#S5.Thmthm3)

## Triage

### What the settlement shows

- **Proved by `Transport.kneser_sourceTame_iff` and `Transport.kneser_sourceStronglyTame_iff`.**
  Both classifications have the same admitted parameters throughout the
  source range. The Hall deficits are necessary obstructions and the
  same-index witnesses and mixed-pair exclusion give sufficiency.
- **Published consequence.** At the admitted parameters, Corollary 5.5
  applies at every distinct pair and gives the source's counting formula
  for Lin–Lu–Yau curvature. The excluded parameters have a pair outside
  the hypothesis of that corollary. [Corollary 5.5](https://arxiv.org/html/2612.06772v1#S5.Thmthm5)

## ASSUMED-UNVERIFIED

Literature completeness beyond the source and the bounded preregistration
search is unverified. The classifications here cover the parameter range
of Question 9.1.
