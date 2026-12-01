---
slug: luczak-polcyn-reiher-2024-d3-d4
bibkey: luczakpolcynreiher2024strongbrandtthomasse
doi: 10.48550/arXiv.2406.10745
url: https://arxiv.org/pdf/2406.10745v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3
---

# Łuczak–Polcyn–Reiher Conjecture 5.3

## Problem

Conjecture 5.3 asks for a finite maximal triangle-free graph G satisfying 𝒟₃
and failing 𝒟₄. Definition 1.1 requires that for each positive m at most k
and every 3m-term sequence, some vertex is adjacent to at least m + 1 terms.
The terms are counted by position and may repeat. [Preprint, pp. 3 and 37](https://arxiv.org/pdf/2406.10745v1)

## Motivation

The witness separates two consecutive conditions in the hierarchy for maximal
triangle-free graphs. At level three the argument must cover every multiplicity
vector arising from a nine-term sequence.

## Gap

The cited version states the finite separation as a conjecture. Its
Theorem 5.8 concerns the infinite Henson graph. Priority for the finite
separation remains unverified.

## Route

Use the graph on the sixteen four-bit labels with adjacency given by flipping
one bit or all four bits. Adjacent pairs have no common neighbor and distinct
nonadjacent pairs have two. This makes the graph maximal triangle-free.

For multiplicities c of total 3m, put b = Ac, where A is the graph's
adjacency matrix. If each entry of b is at most m, five-regularity and
the common-neighbor identity force the sum of the squared multiplicities to
lie between 3m and m². This excludes m = 1 and m = 2. For m = 3 equality
forces the weighted ordered edge sum to be 27, whereas each edge contributes
twice. For failure of 𝒟₄, list the twelve labels whose low two bits are
different from 00. Each vertex has a neighbor among the four omitted labels,
so it sees at most four positions in the list.

## Falsifier

The witness would fail if it admitted a triangle or a triangle-free proper
supergraph, if a sequence of length 3, 6 or 9 had all neighbor counts at most
one third of its length, or if the exhibited twelve-term sequence had a
vertex with five adjacent positions.

## Evidence

The Lean theorem supplies a finite vertex type and a simple graph.
Maximality is with respect to edge inclusion among graphs with no
three-clique. The definition `HasD` uses functions from `Fin (3 * m)` as
sequences and the cardinality of a subtype of their positions as the
neighbor count.

## Triage

- [proved: D5/S3/Combinatorics/Graph/TriangleRegularity/BrandtThomasseD3D4.luczak_polcyn_reiher_conjecture_5_3]
  The sixteen-vertex folded cube satisfies the stated finite separation.

## ASSUMED-UNVERIFIED

The source wording and locators follow the cached reading of the versioned
preprint. The journal version and priority for this exact finite separation
remain unverified.
