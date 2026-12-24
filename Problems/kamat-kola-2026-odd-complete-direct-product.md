---
slug: kamat-kola-2026-odd-complete-direct-product
bibkey: kamatkola2026avddirect
doi: 10.48550/arXiv.2612.35150
url: https://arxiv.org/abs/2612.35150v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff
---

# Kamat–Kola’s odd complete graph direct-product problem

## Problem

> Moreover, the exact value of $\chi^{\prime\prime}_{a}(K_{m}\times K_{n})$ is still unknown for odd integers $m$ and $n$.

Vandita Narayan Kamat and Srinivasa Rao Kola, *A Note on Adjacent Vertex
Distinguishing Total Colorings of Direct and Skew Products of Graphs*,
arXiv:2612.35150v1, §4, p. 7. [Published question](https://arxiv.org/pdf/2612.35150v1#page=7) ·
[Library note](../Library/EdgeLabeling/kamatkola2026avddirect.md)

## Motivation

In the direct product on `Fin m × Fin n`, adjacency means that both
coordinates differ. A proper total coloring distinguishes adjacent vertices,
adjacent edges and incident vertex–edge pairs. The AVD condition compares
the sets consisting of each vertex's own color and all its incident-edge
colors at the ends of every edge.

## Gap

Theorem 2.16 in the source gives an upper bound of $\Delta+3$ for distinct
prime orders at least five. The degree obstruction gives $\Delta+2$ when
both factors are nontrivial. The exact threshold and the uniform result for
odd composite orders and repeated orders are the target of #46473.
[Source, Theorem 2.16](https://arxiv.org/pdf/2612.35150v1#page=5) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/46473)

## Route

For nontrivial factors put $\Delta=(m-1)(n-1)$. If a palette has only
$\Delta+1$ colors, properness forces both ends of an edge to see the whole
palette. For the upper bound, swap factors when needed to put an order of
at least five in the columns. Walecki cycles partition the row edges.
The base matchings supply one edge from each vertex to every other row
and the midpoint coloring uses all $m$ base colors at each vertex.
The residual factors are Hamilton cycles because their column displacements
are units. The selected cuts form one matching, missing precisely the
distinguished row. The remaining paths have even length, including in the
factor with three cuts. Alternating two private colors on each factor's
remaining paths confines each missing private color to a single row.
The shared color is absent precisely on the distinguished row.
The palette thus has $m+1+(m-1)(n-2)=\Delta+2$ colors, and adjacent
vertices omit different colors.

The three-by-three product has a separate six-color witness. A singleton
factor gives a nonempty edgeless product and hence requires exactly one color.

## Falsifier

A proper AVD total coloring below the asserted threshold would contradict
the lower bound. For an upper-bound witness, a repeated color at an incident
vertex–edge pair or at two adjacent vertices or edges, or equal complete
local color sets at the ends of an edge, would invalidate the witness.

## Evidence

The Lean theorem `OddCompleteProduct.avd_odd_complete_product_iff` quantifies
over every natural palette size $k$ and every pair of odd natural orders,
which are positive. It gives the existence of a proper AVD total coloring
in `Fin k` exactly when $k$ is at least the stated threshold.
[Lean source](../D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.lean) ·
[Independent mathematical review](https://github.com/the-omega-institute/trureturing/issues/46473#issuecomment-7953129543)

## Triage

### What the settlement shows

`D5/S3/Combinatorics/Graph/EdgeColouring/OddCompleteProduct.avd_odd_complete_product_iff`
proves the sharp value $1$ with a singleton factor and $\Delta+2$ for all other
positive odd orders. The omitted-color confinement accounts for adjacent
distinction, and the equal-degree obstruction makes the palette sharp.
This improves the source's $\Delta+3$ bound for distinct odd primes at
least five and establishes the coloring conjecture for the odd complete
direct products. The source's general question for two
$(\Delta+1)$-edge-chromatic factors remains outside this settlement.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature search in #46473 remains
unverified. [Literature scope](https://github.com/the-omega-institute/trureturing/issues/46473)
