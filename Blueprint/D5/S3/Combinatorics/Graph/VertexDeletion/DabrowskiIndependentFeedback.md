# Dabrowski et al., Open Problem 2

## Abstract

A claw-free near-bipartite line graph has feedback minima four and five.

**Theorem 1.1 (A strict price of independence in a claw-free graph).**

$$\begin{aligned}\exists (G: \mathrm{SimpleGraph} (\mathrm{Fin} 14)) (m, n: \mathbb{N}),\\\neg \mathrm{InducedClaw}(G) \land (\exists S: \mathrm{Finset} (\mathrm{Fin} 14), \mathrm{IsIndependentFeedback}(G, S)) \land\\\mathrm{IsLeast}(\mathrm{feedbackSizes}(G), m) \land\\\mathrm{IsLeast}(\mathrm{independentFeedbackSizes}(G), n) \land m < n\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.openProblem2` (`✓ std3`). ∎

*Resolves.* `Problems/dabrowski-et-al-2024-open-problem-2` (proved) by `D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.openProblem2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dabrowski-et-al-2024-open-problem-2","declaration_gid":"D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.openProblem2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Konrad K. Dabrowski, Matthew Johnson, Giacomo Paesani, Daniël Paulusma, Viktor Zamaraev (2024). *On the price of independence for vertex cover, feedback vertex set and odd cycle transversal*. DOI: [10.1016/j.ejc.2023.103821](https://doi.org/10.1016/j.ejc.2023.103821). URL: <https://arxiv.org/abs/1910.05254v1>.

*Commentary.*

InducedClaw(G) means that the Mathlib star on Fin 4 centered at 0 has an induced embedding into G. A feedback set has an acyclic induced complement. IsIndependentFeedback also requires that the deleted vertices form an independent set. The two size sets contain precisely the finite cardinalities of deletions satisfying their respective predicates.

Use the path on vertices 0 through 10 with added edges (1,10), (2,7), (3,9), and (6,10), and take its line graph. Label the path edges 0 through 9 in order and the added edges 10 through 13 in the displayed order. The neighbors of an edge split according to its two endpoints, so three pairwise nonadjacent neighbors cannot occur.

Deleting {10,11,12,13} gives the ordinary upper bound. Deleting {0,2,4,6,9} gives the independent upper bound. Each surviving induced graph embeds into a path. Any feedback set must meet every certified cycle. The complete bounded search on seven triangle supports rejects budget 3. On those supports and six longer cycle supports, with independence required, it rejects budget 4. Thus the two least sizes are 4 and 5.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/VertexDeletion/DabrowskiIndependentFeedback.openProblem2`
