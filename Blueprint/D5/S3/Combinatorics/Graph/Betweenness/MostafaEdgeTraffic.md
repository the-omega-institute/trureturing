# First-edge traffic along a bypassed degree-two chain

## Abstract

Endpoint betweenness comparisons on a degree-two chain with an outside bypass.

**Theorem 1.1 (A bypassed chain excludes two strict endpoint comparisons).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic.not_reverses_of_chain_bypass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic.not_reverses_of_chain_bypass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

Take a simple path in a finite simple connected graph, with degree two at each interior vertex. The two endpoint scores cannot both lie strictly below their adjacent path scores if an endpoint-to-endpoint walk avoids the path interior. The comparisons themselves force the path to have at least two edges. On a three-vertex path graph the endpoints have score zero and the center has positive score, so the bypass condition is needed.

First-edge traffic from a vertex across an edge sums, over all other targets, the fraction of shortest walks that start across that edge. The two outgoing values at a degree-two vertex sum to the number of other vertices. An alternate walk bounds the sum of the two traffic values in opposite directions along an edge by that same number. These bounds make forward traffic nondecreasing along the chain, using the complement of backward traffic at the terminal endpoint.

A bypass provides an alternate walk around each path edge. Each strict score comparison forces more traffic from the endpoint into the chain than from its degree-two neighbor back to it. The two traffic inequalities contradict forward monotonicity and the complementary traffic sum at the first interior vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic.not_reverses_of_chain_bypass`
- Dependency: [D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph](MostafaSpearmanGraph.md)
