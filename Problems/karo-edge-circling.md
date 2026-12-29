---
slug: karo-edge-circling
bibkey: karo2023edgecircling
doi: null
url: https://mathoverflow.net/questions/445695
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/KaroEdgeCirclingBound.result
---

# Circle numbers on edges of a graph

## Problem

For every finite simple undirected graph on `k` vertices and every assignment
of two distinct labels from `{1,2,3}` to each edge, can one choose at most
`⌈3k/2⌉` legal marks so that each edge has an endpoint that sees both its labels?
A mark is an edge-label pair with the label present on that edge. A vertex sees
a label when an incident edge has a mark for it. Both labels on one edge may be
marked. The two witnessing marks must be incident to one shared endpoint of the
edge under consideration. Either endpoint can serve as the witness, including
when both qualify. [Karo's question](https://mathoverflow.net/questions/445695) ·
[Karo's clarification](https://math.stackexchange.com/questions/4698545/circle-numbers-on-edges-of-a-graph/4700126#comment9947170_4700126)

## Motivation

The problem asks how many legal marks suffice when the two labels of an edge
must be seen together. The theorem bounds a set of marks `C` by
`2 * card C ≤ 3 * k`, giving `⌊3k/2⌋` and hence the source's ceiling bound.

## Gap

Separate witnesses for the two labels can lie at opposite ends of an edge.
Steven's cross-post answer supplies separate witnesses. The shared endpoint
is the extra condition settled here. The MathOverflow source check recorded
zero answers, and exact-title searches in arXiv and Crossref found no relevant
later answer. [Steven's answer](https://math.stackexchange.com/a/4700126) ·
[Issue #47628](https://github.com/the-omega-institute/trureturing/issues/47628)

## Route

Fix one distinguished label. Take a maximal matching among edges missing
that label and mark both labels on each matching edge. Every edge missing
the distinguished label shares a vertex with a matching edge and sees both
labels there.

Extend these marks to a maximal set in which each mark occupies two distinct
vertex-label slots, one at each endpoint, with no slot used twice. At
saturation, each legal label on an edge is seen at some endpoint, since if
both slots were free the corresponding mark could be added.

Partition the unfilled slots that admit a legal mark according to whether
their label is distinguished. Every remaining edge has one label in each
class. Fill the smaller class, using at most one added mark per slot. An
endpoint that already saw the label from the other class now sees both.
If the saturated set has `m` marks and there are `u` unfilled usable slots,
then `2m + u ≤ 3k`. The repair costs at most `⌊u/2⌋` marks. The earlier
issue author supplied this matching and slot construction.
[Proof discussion](https://github.com/the-omega-institute/trureturing/issues/47628#issuecomment-8174304953)

## Falsifier

A finite labelled simple graph for which every legal set satisfying the
shared-endpoint condition has more than `⌊3k/2⌋` marks would refute the
strengthened bound. A minimum above `⌈3k/2⌉` would also refute the source bound.

## Evidence

The source theorem compiled in Lean and was replayed against the
frozen Lean4Human target using `propext`, `Classical.choice`, and
`Quot.sound`. Lean allows `k = 0` and represents the graph by a finite
set of pairs of vertices in `Fin k` with first endpoint strictly smaller
than the second. A function on vertex pairs gives the missing label in
`Fin 3`. Each edge carries the other two labels.
[Frozen target replay](https://github.com/the-omega-institute/trureturing/issues/47628#issuecomment-8174591830)

## Triage

Tier 1. `theorem`, resolution `proved`.

### What the settlement shows

**Proved by `result`.** Every graph and label assignment in the stated
domain admits legal marks satisfying the shared-endpoint condition and the
doubled bound `2 * card C ≤ 3 * k`.

**Sharpness by a hand proof.** Partition the six edges of `K₄` into three
perfect matchings and assign each matching a different missing label.
For each label the legal edges form a four-cycle. With only one mark of
that label, the opposite edge in the cycle has neither endpoint incident
to the mark and so cannot see that label. This forces at least two marks
per label and at least six per copy. Two opposite edges in one matching
for each label can carry that label and make it visible at all four vertices,
so six suffice. Disjoint copies require six marks per four vertices because
marks cannot be seen across components. This attains the floor bound for
multiples of four and makes the factor `3/2` sharp. Domotorp supplied the
tight example. [Domotorp's comment](https://mathoverflow.net/questions/445695#comment1151475_445695) ·
[Sharpness argument](https://github.com/the-omega-institute/trureturing/issues/47628#issuecomment-8174397749)

**Open here.** Exact worst-case minima in the other residue classes modulo four.

## ASSUMED-UNVERIFIED

The bounded literature screen leaves worldwide priority unverified.
