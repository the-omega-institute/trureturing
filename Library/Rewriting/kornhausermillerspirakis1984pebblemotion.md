---
bibkey: kornhausermillerspirakis1984pebblemotion
authors: Daniel Kornhauser; Gary Miller; Paul Spirakis
year: 1984
title: "Coordinating Pebble Motion on Graphs, the Diameter of Permutation Groups, and Applications"
doi: 10.1109/SFCS.1984.715921
url: https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf
claim: "Section 2.4, Theorem 2, bounds the length of any solvable labeled pebble-motion instance on an undirected n-vertex graph by O(n^3)."
strata_touched:
  - D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction
license: citation-only
triage: anchor
---

# Cubic length bound for undirected labeled pebble motion

*25th Annual Symposium on Foundations of Computer Science* (1984),
pp. 241–250. The model in §2 uses a graph with $n$ vertices and $p<n$
numbered pebbles occupying distinct vertices. One move transfers a
single pebble along an undirected edge to an unoccupied vertex.
Theorem 2 in §2.4, p. 247, states that if labeling $g$ is reachable
from labeling $f$, it is reachable in $O(n^3)$ moves and such a sequence
can be generated efficiently. The bound joins the exact labeled
placements.
[Model, pp. 242–243](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf#page=2) ·
[Theorem 2, p. 247](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf#page=7) ·
[Proceedings record](https://doi.org/10.1109/SFCS.1984.715921)

`DirectedPebbleReduction.UndirectedEqualOccupiedCubic C` uses Theorem 2
on connected simple graphs on `Fin n` with $0<p<n$, injective placements
of the same `Fin p` labels, equal occupied sets at the endpoints, and
reachability by the stated moves. Intermediate occupied sets may vary.
The uniform $O(n^3)$ bound gives a common natural coefficient $C$ for
the premise. If the asymptotic estimate is specified beyond a threshold,
the finitely many smaller labeled instances have a finite maximum
ratio of shortest length to $n^3$. This paper result supplies the
mathematical premise of the conditional Lean reduction.
[Directed pebble source note](nebel2024directedpebbles.md)
