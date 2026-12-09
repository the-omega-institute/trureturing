---
slug: lei-liu-magnant-shi-2017-tournament-total-rainbow
bibkey: lei2018totalrainbow
doi: 10.1016/j.dam.2017.10.016
url: https://arxiv.org/abs/1701.04283v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix.familyAtOrder
---

# Even total rainbow connection in tournaments

## Problem

Hui Lei, Henry Liu, Colton Magnant and Yongtang Shi pose the following
questions in *Total rainbow connection of digraphs*, §4, p. 16 of
arXiv:1701.04283v2. [Versioned preprint](https://arxiv.org/pdf/1701.04283v2#page=16)

> **Problem 20.** Do there exist $n, k$ with $4 \le k \le 2n - 4$ and $k$ even such that, there exists a tournament $T_{n,k}$ on $n$ vertices with $\overrightarrow{\mathrm{trc}}(T_{n,k}) = k$? Similarly, what happens for $\overrightarrow{\mathrm{strc}}(T_{n,k})$?

The two numbers minimize palette size over total colourings of the vertices
and arcs. For every ordered pair, the ordinary condition requires a directed
path whose arcs and internal vertices have pairwise distinct colours. The
strong condition requires such a path of shortest length.

## Motivation

Theorem 19 of the preprint gives simultaneous realizations for odd $k$ with
$n\ge 5$ and $3\le k\le 2n-3$. Problem 20 asks for even values of the two
parameters. [Preprint](https://arxiv.org/abs/1701.04283v2)

## Gap

The existential questions call for a tournament realizing an even minimum
palette size. The construction below addresses both questions with $k=6$
at every order $n\ge 8$. The remaining even values and smaller orders are
outside its scope.

## Route

### Theorem

For every integer $n \ge 8$, there exists a strongly connected tournament
$T$ on $n$ vertices such that
$\overrightarrow{\mathrm{trc}}(T) = \overrightarrow{\mathrm{strc}}(T) = 6$.
Since $6$ is even and $4 \le 6 \le 2n - 4$ throughout this range, the same
tournament answers both existential questions at every such order.

### Proof

Replace vertex 7 of an eight-vertex tournament by a transitive tournament on
$n-7$ vertices and inherit the base orientation between fibres. A six-colouring
lifts base rainbow geodesics between distinct fibres. Projecting and simplifying
any competing path gives a base path of no greater length, which proves
shortestness of the lift. Within the replacement fibre, an increasing pair
uses the direct arc and a decreasing pair uses a rainbow three-arc geodesic
through base vertices 2 and 5. This gives strong connectivity and both upper
bounds.

A total-rainbow path of positive length $\ell$ uses $2\ell-1$ distinct colours,
so at most five colours force $\ell\le 3$. Choose a representative of vertex 7.
For six ordered pairs in this copy of the base, projection forces each rainbow
path to be the lift of its unique three-arc base geodesic. The six paths force
the colours of vertex 3 and arc $3\to6$ to form the same unordered pair as the
colours of vertex 5 and the arc from 5 to the representative of 7. The path
from 3 through 6 and 5 to that representative requires the colour of
$3\to6$ to differ from both colours in the latter pair. This contradiction
excludes every palette of at most five colours for ordinary total rainbow
connection and therefore also for strong total rainbow connection.

## Falsifier

A total colouring of any constructed tournament with at most five colours
that supplies a total-rainbow directed path for every ordered pair would
refute the lower bound. An ordered pair lacking a total-rainbow geodesic
under the specified six-colouring would invalidate the proposed upper-bound
witness.

## Evidence

The Lean theorem `TotalRainbowConnectionSix.TransitiveReplacement.familyAtOrder`
supplies the orientation on `Fin 7 ⊕ Fin ((n - 8) + 1)`, proves that the carrier
has cardinality $n$ and the orientation is a strongly connected tournament, and
establishes both minima. The Reg registration has validated source binding to the strong total rainbow
connection number of $R$ and records continuation `.unknown`. [Family admission #42068](https://github.com/the-omega-institute/trureturing/issues/42068)

## Triage

Theorem. The simultaneous realization at $k=6$ answers both existential
questions in Problem 20.

## ASSUMED-UNVERIFIED

Priority beyond the checked sources remains unverified. The prior-art check
covered both arXiv versions, searches for the exact paper and Problem 20,
relevant repository records, and the titles of all 24 works returned by
OpenAlex for citations to record W2576610082. [Search scope #42040](https://github.com/the-omega-institute/trureturing/issues/42040) · [OpenAlex record](https://openalex.org/W2576610082)
