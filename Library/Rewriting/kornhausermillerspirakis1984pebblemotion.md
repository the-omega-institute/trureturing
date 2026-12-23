---
bibkey: kornhausermillerspirakis1984pebblemotion
authors: Daniel Kornhauser; Gary Miller; Paul Spirakis
year: 1984
title: "Coordinating Pebble Motion on Graphs, the Diameter of Permutation Groups, and Applications"
doi: 10.1109/SFCS.1984.715921
url: https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf
claim: "Section 2.4, Theorem 2, gives an O(n^3)-move sequence between reachable labeled pebble placements on a connected undirected n-vertex graph."
strata_touched:
  - D5/S3/Combinatorics/Graph/ArcSemigroup/DirectedPebbleReduction
license: citation-only
triage: anchor
---

# Cubic length bound for undirected labeled pebble motion

*25th Annual Symposium on Foundations of Computer Science* (1984), pp. 241–250.

## Verified locator

[Proceedings DOI 10.1109/SFCS.1984.715921](https://doi.org/10.1109/SFCS.1984.715921) ·
[Original proceedings scan](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf)

Section 2.4, Theorem 2, is on printed page 247 (PDF page 7). If labeling
$g$ is reachable from labeling $f$, the theorem gives a sequence of
$O(n^3)$ moves to the exact labeled placement $g$ and states that such a
sequence can be generated efficiently.
[Theorem 2, p. 247](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf#page=7)

In the connected simple undirected case used here, $p<n$ numbered pebbles
occupy distinct vertices of an $n$-vertex graph. Unoccupied vertices are
unlabeled holes. Each move slides one pebble along an edge into a hole.
[Model, pp. 242–243](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf#page=2) ·
[General remarks, p. 243](https://www.cs.cmu.edu/~glmiller/Publications/Papers/KMS84.pdf#page=3)

## Use in the Lean reduction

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
