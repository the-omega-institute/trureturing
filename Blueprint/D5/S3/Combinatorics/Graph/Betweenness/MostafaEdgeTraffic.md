# First-edge traffic along a bypassed degree-two chain

## Abstract

A degree-two chain with an outside bypass obstructs simultaneous reversal.

**Theorem 1.1 (A bypassed chain rules out simultaneous reversal).**

Lean statement: `D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic.not_reverses_of_chain_bypass`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic.not_reverses_of_chain_bypass` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mostafa Mohamed Samy Mostafa (2026). *A Cyclomatic Phase Transition for Degree-Betweenness Rank Inversion in Connected Graphs*. DOI: [10.48550/arXiv.2612.25511](https://doi.org/10.48550/arXiv.2612.25511). URL: <https://arxiv.org/abs/2612.25511v1>.

*Commentary.*

In a finite simple connected graph, take a simple path of length at least two with degree two at each interior vertex and degree greater than two at both endpoints. An endpoint-to-endpoint walk whose support avoids the path interior gives an alternate walk around each path edge.

First-edge traffic from a vertex across an edge sums, over all other targets, the fraction of shortest walks that start across that edge. The two outgoing values at a degree-two vertex sum to the number of other vertices. An alternate walk bounds the sum of the two traffic values in opposite directions along an edge by that same number. These bounds make forward traffic nondecreasing along the chain, using the complement of backward traffic at the terminal endpoint.

Strict betweenness reversal forces more traffic from the higher-degree endpoint into the chain than from its degree-two neighbor back to it, at both ends. The two strict inequalities contradict forward monotonicity and the complementary traffic sum at the first interior vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic.not_reverses_of_chain_bypass`
