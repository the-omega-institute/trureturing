# Embedding activities and minimum computation-tree activities

## Abstract

A ribbon hypergraph with five hyperedges refutes Problem 62 of Tóthmérész.

**Definition 1.1 (The universal assertion in Problem 62).**

Lean statement: `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.claim`

*Formalization.* `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.claim` (`✓ std3`).

*Citation.* Lilla Tóthmérész (2026). *The two-variable hypergraph Tutte polynomial via embedding activities and computation-tree activities*. DOI: [10.37236/13306](https://doi.org/10.37236/13306). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf>.

*Commentary.*

Quantify over all finite connected incidence graphs, with distinct labels for the hyperedge occurrences and for the vertices. Give each node a cyclic order of its incident edges and choose one based incidence with either endpoint as its start. A hypertree is an integer vector of emerald degrees minus one in a spanning tree.

Starting at the base, the tour crosses a tree incidence before rotating and rotates in place at an omitted incidence. A Jaeger tree sees every omitted incidence first at its emerald endpoint. The embedding order lists the emerald nodes by first visit. Agreement is required for every representing Jaeger tour, which Theorem 24 of the paper associates uniquely with the hypertree.

The assertion asks for one decision tree whose branches query each hyperedge once. Each query has children indexed from zero through the maximum hypertree coordinate of its label. A hypertree follows the child indexed by its current coordinate. The two orders must give the same internal and external activity sets. Internal passivity means that a unit can move from the label to an earlier label and leave a hypertree. External passivity reverses the transfer.

**Theorem 1.2 (A five-hyperedge counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/tothmeresz-2026-hypergraph-embedding-ct-min` (refuted) by `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"tothmeresz-2026-hypergraph-embedding-ct-min","declaration_gid":"D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Lilla Tóthmérész (2026). *The two-variable hypergraph Tutte polynomial via embedding activities and computation-tree activities*. DOI: [10.37236/13306](https://doi.org/10.37236/13306). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p7/pdf>.

*Commentary.*

Use emerald nodes a, b, c, d, e and violet nodes u, v, w, x. Their cyclic neighbor lists in those orders are uv, uxw, vxw, wx, uv and aeb, ace, bcd, cdb. Start at b on incidence bu. Eight selected spanning trees supply the hypertrees and transfers used in the proof. Their based tours certify the Jaeger condition and the needed order comparisons.

For hypertree 00111 the transfers e to a, c to b, d to b and e to b make each label other than b passive in at least one embedding direction. The root must be active in both directions, forcing b. Every hypertree with b-coordinate one then takes the same child and has the same second label.

At that child, the candidates a, c, d and e fail on 01101, 01110, 01200 and 01011 respectively. Each has an embedding transfer but cannot make the corresponding transfer through b. Each forbidden transfer would saturate two emerald degrees, forcing all four incidences of a cycle into its purported spanning tree.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.claim`
- Truth anchor: `D5/S0/Certificates/Combinatorics/TothmereszProblem62Refutation.result`
