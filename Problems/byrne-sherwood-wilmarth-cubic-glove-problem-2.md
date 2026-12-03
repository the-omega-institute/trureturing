---
slug: byrne-sherwood-wilmarth-cubic-glove-problem-2
bibkey: byrne2026cleanhandshake
doi: 10.48550/arXiv.2610.17602
url: https://arxiv.org/abs/2610.17602v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/CleanHandshake/Model
  - D5/S3/Combinatorics/CleanHandshake/CubicRepair.gloveNumber_le_bisection_repair
  - D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.normalizedCubicGloveMax_limsup
---

# The asymptotic cubic glove maximum

## Problem

Problem 2 of Byrne, Sherwood and Wilmarth asks for Mgl(3), the limsup of
Mgl(3,n)/n, where Mgl(3,n) is the maximum of the least used physical-glove
cost of clean handshake schedules over simple cubic graphs on n vertices.
All positive admissible orders are even n ≥ 4, and disconnected graphs
are included. Each edge must be executed once under the cleanliness and
contamination transitions of Definition 1.
[Problem 2, §4](https://arxiv.org/pdf/2610.17602v2#page=15) ·
[Issue #37077](https://github.com/the-omega-institute/trureturing/issues/37077)

## Motivation

Each physical glove has two sides and a directly touched side has a
unique player owner. This gives a lower bound of half the order. The
question asks how close the maximum cubic glove number comes to this
bound uniformly as the order grows.

## Gap

An equal bisection of a general cubic graph can have many crossing edges
at exceptional vertices. The upper estimate must control the number of
edges outside a crossing matching and preserve cleanliness over the
whole original schedule.

## Route

**Finite repair inequality.** Let G be a finite simple graph on n vertices
with equal halves X,Y. Let M be a matching of crossing edges and R the
crossing edges outside M. Then

$$
\operatorname{gl}(G)\le n/2+|R|.
$$

Extend the matching's pairing to a bijection between the halves. Allocate
one glove to each pair, designating its first side for the member of X.
Execute all edges within X with two gloves while keeping the second
side labels empty. Execute the matched crossings with their paired
gloves. Execute all edges within Y with their second sides as direct
contact sides, each empty or bearing just its designated player's label.
The unions between first sides preserve this invariant. Append each
edge in R with one distinct fresh glove. The two sides of that glove
are empty before its sole move. Empty phases are allowed, every original
edge appears exactly once, and the total cost is at most n/2+|R|.
The construction allows isolated vertices in the retained graph.

Alternatively complete the two halves to cliques and apply the sufficiency
construction of Theorem 5(a). For n ≥ 4 the completion has no isolates.
Retain only the moves for G outside R. At corresponding times the
recomputed labels are subsets of the full trace's labels. Skipped moves
only enlarge the full labels, retained updates are monotone in their
inputs, and the cleanliness tests are downward closed. A two-glove move
in a clean trace has distinct physical gloves, because using the two
oriented sides of one glove would force the two post-move singleton
labels of distinct players to be equal. Hence recomputing the retained
updates is well-defined. Appending the fresh repair gloves gives the
same inequality.
[Definition 1 and §3.5](https://arxiv.org/pdf/2610.17602v2)

**Uniform upper bound.** For ε > 0 choose δ = min(ε/4, 1/2).
Theorem 1.4 of Anastos, Cooley, Kang and Kwan gives a threshold N(3,δ)
and, for every simple cubic graph at admissible order n ≥ N, an equal
bisection with at most δn noninternal vertices. A cubic vertex is
noninternal exactly when it has more than one crossing neighbor.
Let B be the noninternal vertex set. Delete the crossing edges
incident to B. The remaining crossing graph is a matching, since all
other vertices have crossing degree at most one. The number of
omitted crossing edges satisfies

$$
|R|\le\sum_{v\in B}\deg_G(v)=3|B|\le3\delta n.
$$

Thus gl(G)/n ≤ 1/2+3δ < 1/2+ε. Every vertex touches a glove side, and
the first direct label persists. Different vertices require distinct
sides, so gl(G)/n ≥ 1/2.
[Theorem 1.4](https://arxiv.org/pdf/2307.06453v2#page=3) ·
[Source note](../Library/Asymptotics/anastos2025partitioning.md)

**Attainment and limit.** There are finitely many labeled simple
graphs at order n, and relabeling carries edges, labels, cleanliness
and cost bijectively. A cubic graph exists at every even n ≥ 4,
for example a cycle with its antipodal matching. Conversely degree
sum forces even order and simplicity forces n ≥ 4. Taking maxima
preserves the bounds. For every ε > 0 and every admissible n ≥ N,

$$
1/2\le M_{\mathrm{gl}}(3,n)/n<1/2+\varepsilon.
$$

Consequently the normalized maximum converges to one half along the
positive admissible orders. Its limsup, Mgl(3), is one half. At order
four the maximum is three because the only cubic graph is K4.

## Falsifier

A graph and bisection with a chosen crossing matching for which every
clean schedule costs more than n/2+|R| would refute the finite bound.
Failure of the uniform bisection threshold would invalidate the cited
asymptotic route.

## Evidence

The finite repair theorem exhibits a clean schedule on the original graph.
The asymptotic module proves minimum attainment, the side-count lower
bound, admissible orders, maximum attainment, matching repair count,
uniform epsilon bound, convergence and limsup. The last three statements
take the published cubic specialization of Theorem 1.4 as an explicit
proposition argument.

```lean
theorem normalizedCubicGloveMax_limsup
    (hB : ApproximateInternalBisection) :
    limsup normalizedCubicGloveMax admissibleAtTop = (1 / 2 : ℝ)
```

The complete paper proof supplies hB using the published source theorem.
[Finite repair](../D5/S3/Combinatorics/CleanHandshake/CubicRepair.lean) ·
[Asymptotic endpoint](../D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic.lean) ·
[Public proof](https://github.com/the-omega-institute/trureturing/issues/37077#issuecomment-7299535458)

## Triage

The cubic Problem 2 has answer 1/2, with convergence along all
admissible orders. The probabilistic bisection proof is outside
the Lean development.

## ASSUMED-UNVERIFIED

A bounded search found no earlier independent solution to this cubic
problem. The public proof on issue #37077 is contemporaneous. Global
priority remains unverified. The earlier literature and the limitation
of Theorem 5(a) are documented in the source note.
