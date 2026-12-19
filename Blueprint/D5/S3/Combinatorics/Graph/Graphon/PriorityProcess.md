# The uniformly ordered graphon host

## Abstract

The graph is sampled by independent uniform threshold marks on distinct unordered vertex pairs.

Fix a sample size n and a symmetric Borel-measurable graphon with values in the unit interval. H is the host drawn from uniform types and independent edge marks. Order sorts its realized edges by independent continuous priorities. On the atom H=G the order is a bijection from the |E(G)| positions to E(G), so the specified order o ranges over exactly these bijections.

**Theorem 1.1 (The uniformly ordered graphon host).**

$$\begin{aligned}G : SimpleGraph(Fin(n)), P(H=G)>0, o : Fin(|E(G)|) \equiv E(G)\\\implies P(Order=o \mid H=G)=1/(|E(G)|!).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/PriorityProcess.graphonPriorityOrder_cond_host` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The graph is sampled by independent uniform threshold marks on distinct unordered vertex pairs. Independent continuous priorities have no ties almost surely. Conditional on any host of positive probability, each order of its realized edges has probability one over the factorial of its edge count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/PriorityProcess.graphonPriorityOrder_cond_host`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/HittingWindow](HittingWindow.md)
