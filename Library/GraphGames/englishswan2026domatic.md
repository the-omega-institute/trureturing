---
bibkey: englishswan2026domatic
authors: Sean English, London Swan
year: 2026
title: "On the Domatic Game"
doi: 10.48550/arXiv.2603.13522
url: https://arxiv.org/abs/2603.13522v1
claim: "Conjecture 3.8 bounds the absolute difference between the two starter-specific domatic game numbers by one."
strata_touched:
  - D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic
license: citation-only
triage: anchor
---

# English and Swan on the domatic game

The introduction defines the game, its domination win condition and the two
starter-specific maxima. Theorem 3.2 gives palette monotonicity for a fixed
starter. Theorem 3.7 bounds each starter's maximum by twice the other maximum
plus one. Conjecture 3.8 in §3.2, p. 12, states “For all graphs $G$,
$|\operatorname{dom}_g(G,A)-\operatorname{dom}_g(G,B)|\le1$.”
Lean encodes this on nonempty finite simple graphs. It uses `Fin k` for a
palette of size $k$, `domaticGameNumber` for the positive winning palette
maximum, `Player.alice` and `Player.bob` for $A$ and $B$, and `Nat.dist` for
the absolute difference.
The examples that follow attain the difference in both directions.
[Definitions](https://arxiv.org/pdf/2603.13522v1#page=1) · [Conjecture 3.8 and examples](https://arxiv.org/pdf/2603.13522v1#page=12)

## Verified locator

DOI 10.48550/arXiv.2603.13522

Versioned source https://arxiv.org/abs/2603.13522v1

## Literature search

The reviewed literature covers the game introduced by Hartnell and Rall
and Smirnov's fixed-starter palette and subgraph results. The preregistration
records the sources searched without finding a separate settlement of the
starter conjecture. External priority remains unverified.
[Hartnell and Rall](https://arxiv.org/abs/2508.10754v1) · [Smirnov](https://doi.org/10.61091/ars168-07) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/45480)
