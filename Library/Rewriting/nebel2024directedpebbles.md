---
bibkey: nebel2024directedpebbles
authors: Bernhard Nebel
year: 2024
title: "The Computational Complexity of Multi-Agent Pathfinding on Directed Graphs"
doi: 10.1016/j.artint.2023.104063
url: https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf
claim: "Lemma 6 gives a polynomial bound on the length of solvable simple-move plans on strongly connected directed graphs. The paragraph following Lemma 6 gives O(|V|^5)."
strata_touched:
  - D5/S3/Combinatorics/Graph/ArcSemigroup/PolynomialBound
license: citation-only
triage: anchor
---

# Directed labeled-pebble input

## Verified locator

*Artificial Intelligence* 328 (2024), 104063. In the author manuscript,
§§3.1 and 3.3 specify finite simple directed graphs, injective states of a
fixed set of labeled agents, and a simple move that sends one agent along
an arc to a vacant vertex. Section 5, p. 12, Lemma 6 establishes polynomial
plan length on strongly connected digraphs for solvable instances with
simple moves only. The subsequent paragraph specifies $O(|V|^5)$.
[Article](https://doi.org/10.1016/j.artint.2023.104063) ·
[Author manuscript](https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf#page=12)

The bound is uniform in the graph, label set, injective initial state and
reachable final state. It includes a single vacant vertex and also multiple
vacant vertices. With no agents or no vacancies, only the original state is
reachable by simple moves, and a zero-length plan suffices. A strongly
connected one-vertex component is covered by these degenerate cases.

The proof uses the undirected cubic plan-length bound of Kornhauser,
Miller and Spirakis (FOCS 1984, Theorems 1–2) and polynomial-length inverses
of simple directed moves along cycles. The directed inverse overhead is
quadratic in graph order, producing the fifth power.
[Undirected source](https://doi.org/10.1109/sfcs.1984.715921)

Nebel's §7, Lemma 20, p. 26, also gives polynomial-length plans for ordinary
multi-agent pathfinding on arbitrary digraphs, including the simple-move
case. This component compression is relevant to arc words, whose fiber
labels can merge. In the Lean reduction `PebbleBound C` is an explicit
propositional hypothesis encoding the local bound with a common natural
constant $C$. The mathematical proof of Lemma 6 is an external library
obligation.
[Arbitrary digraphs](https://gki.informatik.uni-freiburg.de/papers/nebel-aij-23-preprint.pdf#page=26)
