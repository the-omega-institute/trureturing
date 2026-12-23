---
slug: osaye-2026-tournament-average-eccentricity-conjecture-41
bibkey: osaye2026tournamentseccentricity
doi: 10.48550/arXiv.2610.35970
url: https://arxiv.org/html/2610.35970v1#S4.Thmconjecture1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Walks/SolidResolvingTournamentBase.directedDistance
  - D5/S3/ConceptDynamics/GraphIrregularity/LinkIrregularTournamentExistence.IsTournament
---

# Osaye's equal-layer bound for average tournament eccentricity

## Problem

Fadekemi Janet Osaye, *Average eccentricity in k-connected tournaments*,
arXiv:2610.35970v1, Section 4, Conjecture 4.1, states:

> Let $k\geq 1$ and let $n$ be a multiple of $k$ with $n\geq 3k$. Then every
> $k$-connected tournament $T$ of order $n$ satisfies
> $\operatorname{avec}(T)\leq\operatorname{avec}(T_{n,k})=n/(2k)-1/2+(6k-3)/n$.

Section 4 derives the exact comparison mean and repeats it in Conjecture 4.1.
[Section 4 calculation](https://arxiv.org/html/2610.35970v1#S4.Ex33) · [Conjecture 4.1](https://arxiv.org/html/2610.35970v1#S4.Thmconjecture1)

Here a tournament is a loopless orientation of a complete graph.
Deleting any set of fewer than $k$ vertices must leave a strongly connected
induced digraph. The mean averages the maximum of each vertex's outward
shortest directed distances. [Terminology](https://arxiv.org/html/2610.35970v1#S2)

Proposition 3.3 constructs the comparison tournament with $n/k$ layers of
size $k$. Arcs go forward to the next layer and backward across gaps of two
or more layers. Within each layer, arcs go from lower to higher vertex labels.
[Proposition 3.3](https://arxiv.org/html/2610.35970v1#S3.Thmproposition3)

## Motivation

Unequal end layers can increase the number of consecutive forward steps
at fixed order and connectivity. The equal-layer construction comes from
Dankelmann and Volkmann's work on average distance. Average eccentricity
instead selects the farthest destination from each source before averaging.
[Source bibliography, reference 6](https://arxiv.org/html/2610.35970v1#bib.bib6)

## Gap

The bounded literature screen for issue #45708 found no exact settlement in
its searched scope. The arXiv search for `all:"average eccentricity" AND
all:tournament` returned the conjecture paper alone. The arXiv author follow-up
concerns Eulerian and bipartite Eulerian digraphs. The preregistration also
records arXiv, Crossref, MathDB, GitHub and repository searches. Semantic
Scholar and OpenAlex returned HTTP 429. The finite investigation in #23170
ended unresolved under its stopping criterion. [Issue #45708](https://github.com/the-omega-institute/trureturing/issues/45708) · [Issue #23170](https://github.com/the-omega-institute/trureturing/issues/23170) · [Eulerian follow-up](https://arxiv.org/abs/2611.12951v1)

## Route

Use the source arc rule on the five layer sizes $(1,2,2,2,1)$, with $k=2$ and
$n=8$. For the empty deletion and each of the eight singleton deletions,
bounded walks connect all surviving ordered pairs. For the original graph
and the four equal layers of $T_{8,2}$, distance labels start at zero and
increase by at most one per arc from a fixed source. Induction on walk
length gives the lower bounds, and walks of the labeled lengths attain
them. Taking row maxima gives $(4,3,3,2,3,2,3,2)$ and
$(3,3,2,3,2,3,2,3)$, respectively. The corresponding means are $22/8$
and $21/8$.

## Falsifier

A surviving ordered pair with no directed walk after a permitted deletion
would invalidate the connectivity certificate. An arc along which a
distance label increases by more than one would invalidate the lower-bound
certificate. Failure to attain a label by a walk would invalidate its
upper-bound certificate. The numerical contradiction requires the full
row maxima for the two graphs and $22>21$.

## Evidence

The Lean module
`D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation`
states the entire comparison as `claim : Prop` and refutes it with
`result : ¬ claim`. It uses the repository's tournament predicate and
extended natural directed distance. The internal distance proofs combine
certified walks with a per-arc inequality valid along every walk.

## Triage

Tier 1, external named conjecture refutation. The result has proof shape
`content` and admission basis `open-problem-resolution`. Its proof uses
the exact eccentricities and the induced-subgraph connectivity of the
explicit tournament.

### Unequal-layer family

For $k\geq2$ and $m\geq4$, use $m+1$ layers of sizes $(k-1,k,\ldots,k,1)$,
with $m-1$ interior layers of size $k$. This has $n=km$ vertices. Deleting
fewer than $k$ vertices keeps every interior layer nonempty, so the
surviving layers form a consecutive interval of at least three layers.
Forward steps connect to every later layer, and a backward gap of at least
two is an arc. An adjacent backward move uses the next layer if present,
and otherwise skips two layers back and then steps forward. Three consecutive
layers containing the given layer make a directed cycle through the layers
and allow travel to a lower-index vertex of the same layer.

For $L\geq3$ successive nonempty layers numbered from 1, the distance from
layer $i$ to a later layer $t$ is $t-i$, since an arc can increase the layer
index by at most one. The backward distances are one across a gap of at
least two and two across a gap of one. Within a layer the distances are
zero to the same vertex, one to a higher index, and three to a lower
index. A two-step walk via a different layer cannot return to its starting
layer, since every pair of layers is oriented uniformly. A two-step walk
within a layer remains increasing in the vertex index. Thus the first
vertex in layer $i$ has eccentricity $\max(L-i,2)$ and any other vertex
there has eccentricity $\max(L-i,3)$.

For $L$ equal layers of size $k$, summing the row maxima gives
$kL(L-1)/2+6k-3$. Relative to $m+1$ equal layers, the unequal construction
drops the highest-index vertex of the first layer and all $k-1$ higher-index
vertices of the last layer. All layers stay nonempty and all surviving row
maxima keep their values. The sum decreases by $m+3(k-1)$ and therefore
exceeds the sum for the source's $m$ equal layers by $(k-1)(m-3)>0$.
The Lean result uses the eight-vertex instance. The general construction,
deletion argument and summation are a mathematical follow-up.

## ASSUMED-UNVERIFIED

The bounded search does not establish worldwide priority. The two-parameter
family has the mathematical argument above and remains outside the Lean
declarations.
