# Orthant Locality in Any Dimension: the Hole Criterion

## Abstract

In every dimension, local full-orthant descent is decided by one hole per neighbour block.

Fix integers n ≥ 0 and d ≥ 0. The cells are the integer points of the cube {0, …, 2n−1}^d, and dist is the Manhattan distance between cells. For a label J in {0,1}^d, the block B_J holds the cells p with p_k ≥ n exactly when J_k = 1, so the cube splits into 2^d blocks of side n. A state x gives one bit to every cell. The readout U(x)_J is true when every cell of B_J carries 1. The coarse map G takes a block labelling b to the labelling whose value at J is the OR of b over the labels at Hamming distance at most one from J. A cell map T is ρ-local when T(x)_p depends only on the bits of x at cells within distance ρ of p. The task is to realize G∘U as U∘T, on every state, with a ρ-local T. For d = 3 these are the definitions of WideOctantLocality, and the least radius found here agrees with the radius 2n−1+⌊n/2⌋ proved there.

**Theorem 1.1 (One hole per neighbour block decides realizability).**

$$\begin{aligned}\forall n, d, \rho \in \mathbb{N}, (\exists T, \operatorname{Local}\left(\rho, T\right) \land U \circ T = G \circ U) \Leftrightarrow\\(\forall h_{0} \in B_{0}, \forall (h_{i} \in B_{e_{i}})_{{1 \le i \le d}}, \exists p \in B_{0}, \max_{0 \le i \le d} \operatorname{dist}\left(p, h_{i}\right) \le \rho)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocality.realizable_iff_holeRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here e_i is the label with a single 1 at coordinate i, and B_0 is the block of the cells with every coordinate below n. The right-hand side asks that for one hole h_0 in B_0 and one hole h_i in each neighbour block B_{e_i}, some cell of B_0 sees all d+1 holes within distance ρ.

The general criterion NonlinearOctantLocality.realizes_iff says that a family of local Boolean outputs computes an OR of block ANDs exactly when every choice of one hole per input block is seen by a single output. Applied to the cells of each target block J and the blocks of its closed neighbourhood, it turns realizability into a hole condition at every J. Reflecting the coordinates listed in J, q_k to 2n−1−q_k, preserves distances, sends B_J to B_0 and sends the neighbours of J to the neighbours of 0, so the condition at block 0 implies it everywhere.

**Theorem 1.2 (The least radius is attained and every larger radius works).**

$$\forall n, d, \rho \in \mathbb{N}, \operatorname{Holes}\left(n, d, \rho\right) \Leftrightarrow r\left(n, d\right) \le \rho$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/OrthantLocality.holeRadius_iff_localityRadius_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Holes(n,d,ρ) denotes the right-hand side of the hole criterion, and r(n,d) is the least ρ for which a ρ-local T with U∘T = G∘U exists. The hole condition is monotone in ρ and holds once ρ is at least 2dn, because no two cells are farther apart than that. So the least radius exists and satisfies the condition, and the realizable radii are exactly those with ρ ≥ r(n,d).

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocality.holeRadius_iff_localityRadius_le`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/OrthantLocality.realizable_iff_holeRadius`
- Dependency: [D5/S3/ConceptDynamics/Sufficiency/WideOctantLocality](WideOctantLocality.md)
