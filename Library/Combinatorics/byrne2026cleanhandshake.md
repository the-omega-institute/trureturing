---
bibkey: byrne2026cleanhandshake
authors: John Byrne, Colby Sherwood, Brian Wilmarth
year: 2026
title: "Clean handshake sequences"
doi: 10.48550/arXiv.2610.17602
url: https://arxiv.org/abs/2610.17602v2
claim: "Conjecture 2: for all n, gl(K_n) = n - 1."
strata_touched:
  - D5/S3/Combinatorics/CleanHandshake/Complete
license: citation-only
triage: anchor
---

# Byrne, Sherwood and Wilmarth, clean handshake sequences

The source model uses a finite simple graph of prescribed handshakes, a set of physical gloves with two oriented sides, one- and two-glove moves, contamination sets updated by the displayed union equations, cleanliness at every move, and cost equal to the number of physical gloves appearing in a move. The schedule has exactly one slot for each edge of the graph.

The formalization treats those labels and transitions as an abstract finite combinatorial model. It proves the complete-graph value for every positive order, including the one-player empty schedule.

## Verified locator

Definition 1 specifies the schedule and contamination transition. Section 3.3.2 gives the upper bound, and Conjecture 2 asks for equality. [arXiv version 2](https://arxiv.org/abs/2610.17602v2) · [DOI 10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602)

The pinned source PDF SHA-256 is bfaf74d51b9b6f15070d5abe5b1aaa4659c38baa0e658788b22fbd1f420a59ba.

The preregistered target is the exact minimum over clean schedules. The upper construction uses one glove for each of the first n-1 players, first performs all two-glove handshakes among them, then performs single-glove handshakes with the remaining player. For the lower bound, direct-touch persistence gives one owner per touched side. The endpoint graph on players plus a dummy vertex records the two owners of every used glove. The component deficit and the union transition yield the cross-component contradiction.

## Formal scope

D5.S3.Combinatorics.CleanHandshake.Model gives the source schedule, sides, moves, contamination transitions, cleanliness, exact edge-slot indexing, and used-glove cost.

D5.S3.Combinatorics.CleanHandshake.ComponentDeficit gives the finite SimpleGraph component counting lemma.

D5.S3.Combinatorics.CleanHandshake.Complete proves complete_glove_number, stated as the least element of the set of costs for clean schedules on the complete graph on n players, with least cost n - 1 for every positive n.
