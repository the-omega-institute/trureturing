# Conditional laws of pair arrivals

## Abstract

The early, middle, and absent outcomes are sampled from one product law conditional on the vertex types.

Fix a finite vertex type V and a weight w(e) in the unit interval for every unordered pair e, including diagonal pairs. Under the fixed-type law, Z(e) is its three-valued pair status. Status zero has mass p w(e), status one has mass (q−p) w(e), and status two has mass 1−q w(e).

**Theorem 1.1 (Conditional laws of pair arrivals).**

$$\begin{aligned}0 \le p \le q \le 1, \forall e, 0 \le w(e) \le 1\\\implies Law(Z)=\prod_{e} Law(Z(e)).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/PairArrivals.iIndepFun_pairStatus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The early, middle, and absent outcomes are sampled from one product law conditional on the vertex types. Their cumulative probabilities are the graphon weights multiplied by the two respective cut times.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/PairArrivals.iIndepFun_pairStatus`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/DeletionConnectivity](DeletionConnectivity.md)
