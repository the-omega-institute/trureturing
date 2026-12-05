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
  - D5/S3/Combinatorics/CleanHandshake/CubicRepair
  - D5/S3/Combinatorics/CleanHandshake/CubicAsymptotic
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

## Cubic Problem 2 and prior literature

Section 4 asks for the limsup of the normalized maximum glove number
over cubic graphs, including disconnected ones. Combining the finite
crossing-matching repair inequality with Anastos, Cooley, Kang and
Kwan, Theorem 1.4, gives convergence to one half through the even
orders at least four. The Lean endpoint takes the approximate internal
bisection proposition as an explicit premise.
[Problem dossier](../../Problems/byrne-sherwood-wilmarth-cubic-glove-problem-2.md) ·
[Bisection theorem](../Asymptotics/anastos2025partitioning.md) ·
[Public proof](https://github.com/the-omega-institute/trureturing/issues/37077#issuecomment-7299535458)

The even-order sufficiency construction in Theorem 5(a), §3.5,
is valid. Its printed necessity fails for the star K1,3. With center x
and leaves y,z,w, use two physical gloves A and B. First perform xz
with A+ and B+ directly touching x and z. Then perform xy with A+
and A− directly touching x and y. Finally perform xw with A+ and B−
directly touching x and w. The final union contaminates A− and B+
with y and z after their last direct touches. Both gloves suffice,
and the side-count lower bound gives equality at two. Every 2+2
bisection has two crossing edges incident to x. The cubic repair
argument uses the sufficiency construction alone.
[Theorem 5](https://arxiv.org/pdf/2610.17602v2#page=6)

A bounded prior-solution search covered the repository, arXiv,
MathOverflow, Mathematics Stack Exchange, old glove-puzzle
references and Semantic Scholar. It found the older complete
bipartite contact problem in the Vardi posting and MathWorld.
A MathOverflow discussion includes stars, complete bipartite contacts
and token stacking with a different move grammar. The search found no
earlier independent solution to the cubic extremal Problem 2.
Semantic Scholar reported zero citations to arXiv:2610.17602 at the
audit snapshot. Google returned an access interstitial, and Bing
results were unrelated. The issue's public proof is contemporaneous
with the audit. Global priority remains unverified.
[MathOverflow 10193](https://mathoverflow.net/questions/10193/generalization-of-the-shakehands-condom-puzzle) ·
[Vardi posting](https://www.math.uni-bielefeld.de/~sillke/PUZZLES/condoms-n-m) ·
[MathWorld](https://mathworld.wolfram.com/GloveProblem.html)
