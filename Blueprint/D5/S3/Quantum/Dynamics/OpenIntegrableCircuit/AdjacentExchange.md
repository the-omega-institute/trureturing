# Depth under adjacent sign exchanges

## Abstract

When kappa is at most N, the open integrable circuit depths form an integer interval. A single exchange of adjacent opposite signs changes the depth by at most one, and every consecutive pair in the interval occurs across such an exchange.

Write D(N,S) for depth(N,circuit(N,S)), F for the finite subsets of the natural numbers, and I(a,b) for the inclusive interval of natural numbers from a to b. A placement is feasible when S is contained in I(1,N) and its cardinality is kappa. The sign at site j is determined by membership in S. Subtraction of natural numbers is truncated at zero.

**Definition 1.1 (Adjacent exchange).**

$$\forall N \in \mathbb{N},\; \forall S \in F,\; \forall T \in F,\; (AdjacentExchange\left(N, S, T\right)) \Leftrightarrow (\exists i \in \mathbb{N},\; 1 \le i \land \left(i < N \land \left(\left((i \in S) \Leftrightarrow (\neg (i + 1 \in S))\right) \land \left(\left((i \in T) \Leftrightarrow (i + 1 \in S)\right) \land \left(\left((i + 1 \in T) \Leftrightarrow (i \in S)\right) \land (\forall j \in \mathbb{N},\; (j \ne i \land j \ne i + 1) \Rightarrow ((j \in T) \Leftrightarrow (j \in S)))\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.AdjacentExchange` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indices i and i+1 run over the actual sign positions. The signs there are opposite before the exchange. Their memberships are interchanged, and every other membership is preserved.

**Theorem 1.2 (Unit variation).**

$$\forall N \in \mathbb{N},\; \forall S \in F,\; \forall T \in F,\; (AdjacentExchange\left(N, S, T\right)) \Rightarrow (D\left(N, T\right) \le D\left(N, S\right) + 1 \land D\left(N, S\right) \le D\left(N, T\right) + 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.depth_adjacentExchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the new placement a constant interval contains at most one exchanged site. If it contains the left site, that site is its right endpoint. If it contains the right site, that site is its left endpoint. Trimming the endpoint leaves a constant interval in the old placement, possibly empty. The old run cap thus increases by at most one. Reverse the exchange for the second bound.

**Theorem 1.3 (Exact depth interval).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; \forall d \in \mathbb{N},\; (\exists S \in F,\; (S \subseteq I\left(1, N\right) \land card\left(S\right) = kappa) \land D\left(N, S\right) = d) \Leftrightarrow (kappa \le N \land \left(1 + \left\lfloor\frac{N}{min\left(kappa, N - kappa\right) + 1}\right\rfloor \le d \land d \le 1 + max\left(kappa, N - kappa\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_depth_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A feasible placement has at most N marked sites. For kappa at most N, the depth set is nonempty, its infimum is attained, and minDepth_all supplies the lower endpoint. Any constant interval injects into its sign fiber, giving the upper endpoint, which the placement I(1,kappa) attains. The consecutive-depth theorem supplies all values below that endpoint. For N=0 and kappa=0 the sole depth is one.

**Theorem 1.4 (When a consecutive depth pair occurs).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; \forall d \in \mathbb{N},\; (\exists S \in F,\; \exists T \in F,\; (S \subseteq I\left(1, N\right) \land card\left(S\right) = kappa) \land \left((T \subseteq I\left(1, N\right) \land card\left(T\right) = kappa) \land \left(AdjacentExchange\left(N, S, T\right) \land \left(D\left(N, S\right) = d \land D\left(N, T\right) = d + 1\right)\right)\right)) \Leftrightarrow (kappa \le N \land \left(1 + \left\lfloor\frac{N}{min\left(kappa, N - kappa\right) + 1}\right\rfloor \le d \land d < 1 + max\left(kappa, N - kappa\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_adjacentExchange_depth_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A feasible source placement gives kappa at most N and bounds d below by the minimum. The grouped upper bound applied to the destination bounds d+1 above. Conversely, start at a minimizing placement and move marked sites left across unmarked neighbors. Each move decreases the sum of the marked positions by one. If there is no available leftward move, downward closure follows by induction on the sites, and the marked set is I(1,kappa) by its cardinality. The grouped depth is greater than d, so there is a first move from depth at most d to depth greater than d. The unit bounds force those two depths to be d and d+1.

**Theorem 1.5 (Exact depths before and after the block boundary exchange).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; (0 < kappa \land kappa < N) \Rightarrow (\exists S \in F,\; \exists T \in F,\; (S \subseteq I\left(1, N\right) \land card\left(S\right) = kappa) \land \left((T \subseteq I\left(1, N\right) \land card\left(T\right) = kappa) \land \left(S = I\left(1, kappa\right) \land \left(T = insert\left(kappa + 1, I\left(1, kappa - 1\right)\right) \land \left(AdjacentExchange\left(N, S, T\right) \land \left(D\left(N, S\right) = 1 + max\left(kappa, N - kappa\right) \land D\left(N, T\right) = 1 + max\left(1, max\left(kappa - 1, N - kappa - 1\right)\right)\right)\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.grouped_boundary_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive block lengths, put S=I(1,kappa) and T=insert(kappa+1,I(1,kappa-1)). The two runs of the grouped placement have lengths kappa and N-kappa. After swapping the boundary, the outer runs have lengths kappa-1 and N-kappa-1, with two opposite singleton runs between them. In particular, A^m B^s becomes A^(m-1) B A B^(s-1). For majority length m at least two and minority length s positive, the depth drops from m+1 to m. The endpoint formulas apply in either order of the sign counts.

**Theorem 1.6 (When an exchange exists).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; (\exists S \in F,\; \exists T \in F,\; (S \subseteq I\left(1, N\right) \land card\left(S\right) = kappa) \land \left((T \subseteq I\left(1, N\right) \land card\left(T\right) = kappa) \land AdjacentExchange\left(N, S, T\right)\right)) \Leftrightarrow (0 < kappa \land kappa < N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_adjacentExchange_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exchange requires both sign fibers to be nonempty. When both are nonempty, the grouped placement has a boundary exchange. Empty and monochromatic chains have no exchange.

**Theorem 1.7 (When a depth-changing exchange exists).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; (\exists S \in F,\; \exists T \in F,\; (S \subseteq I\left(1, N\right) \land card\left(S\right) = kappa) \land \left((T \subseteq I\left(1, N\right) \land card\left(T\right) = kappa) \land \left(AdjacentExchange\left(N, S, T\right) \land D\left(N, S\right) \ne D\left(N, T\right)\right)\right)) \Leftrightarrow (\left(0 < kappa \land kappa < N\right) \land 3 \le N)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_adjacentExchange_depth_ne_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At length two the mixed class has just depth two and admits a boundary exchange. In every longer mixed chain the grouped boundary exchange changes the depth by one.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.AdjacentExchange`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.depth_adjacentExchange`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_adjacentExchange_depth_ne_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_adjacentExchange_depth_succ`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_adjacentExchange_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.exists_depth_iff`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuit/AdjacentExchange.grouped_boundary_exchange`
- Dependency: [D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth](../OpenIntegrableCircuitMinDepth.md)
