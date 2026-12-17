# Feasibility and dimension of weighted parallel-path Gram matrices

## Abstract

Two orthogonal endpoints are shared by finitely many paths with disjoint interiors.

Each path has at least two edges. A member of Paths(n) gives strictly positive edge moduli and m(j) + 1 interior labels on branch j. The model uses the dependent disjoint union of these labels and two endpoint labels. The terminal overlap points from the last interior vertex to the right endpoint and carries the phase z(j). The preceding overlaps are positive real. The Gram diagonal is one and each nonedge entry is zero.

For arbitrary nonzero oriented overlaps, the normalization used in the manuscript is a diagonal phase change. Fix the two endpoint phases to one. For each internal vertex use the conjugate of the product of the unit phases on its incoming prefix. Under the congruence that multiplies by the adjoint of this diagonal unitary on the left and by the unitary on the right, the prefix phases cancel on each preceding edge and the terminal phase is the unit phase of the full path product. The statements below use the normalized model.

Write G(P,z) for the normalized Gram matrix. If a branch interior has determinant D, leading and trailing principal cofactors L and R, and interior edge product C, its left and right diagonal losses are a squared times R/D and c squared times L/D. The unsigned coupling rho is acC/D. For one interior label the cofactors and product are one. The gaps subtract the respective sums of losses from one. The resultant W(P,z) sums the couplings multiplied by the phases and the signs (-1) to the power m(j). The total is the sum of the unsigned couplings.

**Theorem 1.1 (Additivity of the attachment matrices).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), ((\forall (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{IsUnit}\left(\operatorname{B}\left(P, j\right)\right)))) \Rightarrow (\operatorname{A}\left(P, z\right)^{*} \cdot \operatorname{blockDiagonal}\left(P\right)^{-1} \cdot \operatorname{A}\left(P, z\right) = \sum_{j:\operatorname{Fin}\left(n\right)} (\operatorname{E}\left(P, z, j\right)^{*} \cdot \operatorname{B}\left(P, j\right)^{-1} \cdot \operatorname{E}\left(P, z, j\right)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.stacked_schur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

B(P,j) is the branch interior, E(P,z,j) contains its two attachments, and A(P,z) is their vertical stack. The inverse of the block diagonal is the block diagonal of inverses. Expanding over the dependent interior index gives the sum of two-by-two matrices.

**Theorem 1.2 (Feasibility at fixed phases).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), ((\forall (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1))) \Rightarrow ((\operatorname{PSD}\left(\operatorname{G}\left(P, z\right)\right)) \Leftrightarrow (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{PD}\left(\operatorname{B}\left(P, j\right)\right))) \land 0 \le \operatorname{leftGap}\left(P\right) \land 0 \le \operatorname{rightGap}\left(P\right) \land \operatorname{abs}\left(\operatorname{W}\left(P, z\right)\right)^{2} \le \operatorname{leftGap}\left(P\right) \cdot \operatorname{rightGap}\left(P\right))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive semidefinite full matrix restricts to each one-path Gram. After a diagonal congruence at the right endpoint, the weighted cycle interior theorem at closing weight zero makes each interior positive definite. The trailing and leading cofactors give the two diagonal losses. The corner cofactor gives the signed coupling. The Schur complement has diagonals leftGap and rightGap and upper-right entry minus the resultant. The general Schur and two-by-two positivity criteria apply to this residual.

**Theorem 1.3 (Rank after elimination).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), ((\forall (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1))) \Rightarrow (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{PD}\left(\operatorname{B}\left(P, j\right)\right)))) \Rightarrow (\operatorname{rank}\left(\operatorname{G}\left(P, z\right)\right) = \sum_{j:\operatorname{Fin}\left(n\right)} (\operatorname{m}\left(P, j\right) + 1) + \operatorname{rank}\left(\operatorname{residual}\left(\operatorname{leftGap}\left(P\right), \operatorname{rightGap}\left(P\right), \operatorname{W}\left(P, z\right)\right)\right)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.rank_eq_add_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Invertible block elimination adds the number of interior labels to the rank of the common endpoint residual. This rank identity requires positive definite interiors and applies also outside the feasible region.

**Theorem 1.4 (Fixed-phase realization dimension).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), ((\forall (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1))) \Rightarrow ((\forall (d: \mathbb{N}), (((\exists (v: \operatorname{Vertex}\left(P\right) \to \mathbb{C}^{d}), (((\forall (i: \operatorname{Vertex}\left(P\right)), (\operatorname{norm}\left(v\left(i\right)\right) = 1)) \land \operatorname{gram}\left(v\right) = \operatorname{G}\left(P, z\right))))) \Leftrightarrow ((((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{PD}\left(\operatorname{B}\left(P, j\right)\right))) \land 0 \le \operatorname{leftGap}\left(P\right) \land 0 \le \operatorname{rightGap}\left(P\right) \land \operatorname{abs}\left(\operatorname{W}\left(P, z\right)\right)^{2} \le \operatorname{leftGap}\left(P\right) \cdot \operatorname{rightGap}\left(P\right)) \land \sum_{j:\operatorname{Fin}\left(n\right)} (\operatorname{m}\left(P, j\right) + 1) + \operatorname{rank}\left(\operatorname{residual}\left(\operatorname{leftGap}\left(P\right), \operatorname{rightGap}\left(P\right), \operatorname{W}\left(P, z\right)\right)\right) \le d)))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.realization_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the fixed-phase feasibility conditions, the rank after elimination is the least ambient complex dimension. The Gram factor realizes this rank and the unit diagonal gives unit vectors.

**Theorem 1.5 (The three residual ranks).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), ((\forall (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1))) \Rightarrow ((\operatorname{PSD}\left(\operatorname{G}\left(P, z\right)\right)) \Rightarrow ((((\operatorname{rank}\left(\operatorname{G}\left(P, z\right)\right) = \sum_{j:\operatorname{Fin}\left(n\right)} (\operatorname{m}\left(P, j\right) + 1) + 2) \Leftrightarrow (\operatorname{abs}\left(\operatorname{W}\left(P, z\right)\right) < \operatorname{sqrt}\left(\operatorname{leftGap}\left(P\right) \cdot \operatorname{rightGap}\left(P\right)\right))) \land ((\operatorname{rank}\left(\operatorname{G}\left(P, z\right)\right) = \sum_{j:\operatorname{Fin}\left(n\right)} (\operatorname{m}\left(P, j\right) + 1) + 1) \Leftrightarrow ((\operatorname{abs}\left(\operatorname{W}\left(P, z\right)\right) = \operatorname{sqrt}\left(\operatorname{leftGap}\left(P\right) \cdot \operatorname{rightGap}\left(P\right)\right) \land 0 < \operatorname{leftGap}\left(P\right) + \operatorname{rightGap}\left(P\right)))) \land ((\operatorname{rank}\left(\operatorname{G}\left(P, z\right)\right) = \sum_{j:\operatorname{Fin}\left(n\right)} (\operatorname{m}\left(P, j\right) + 1)) \Leftrightarrow ((\operatorname{leftGap}\left(P\right) = 0 \land \operatorname{rightGap}\left(P\right) = 0))))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.rank_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the feasible region, the two-by-two rank theorem gives the three possibilities for the residual. A strict determinant inequality gives two, equality with positive diagonal sum gives one, and two zero diagonals give zero.

**Theorem 1.6 (The attained radius interval).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{PD}\left(\operatorname{B}\left(P, j\right)\right)))) \Rightarrow ((\forall (r: \mathbb{R}), (((\exists (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1)) \land \operatorname{abs}\left(\operatorname{W}\left(P, z\right)\right) = r)))) \Leftrightarrow ((0 \le r \land r \le \operatorname{total}\left(P\right) \land (\forall (j: \operatorname{Fin}\left(n\right)), (2 \cdot \operatorname{rho}\left(P, j\right) \le \operatorname{total}\left(P\right) + r)))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.attainable_radius_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The summands have lengths rho(P,j). The triangle inequality gives the upper and lower bounds. For the converse, append a segment of the prescribed radius and apply BalancedPlanarClosure.result to the augmented lengths. Dividing the realized segments by the signed nonzero couplings recovers unit phases.

**Theorem 1.7 (Feasibility with free phases).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), (((\exists (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1)) \land \operatorname{PSD}\left(\operatorname{G}\left(P, z\right)\right))))) \Leftrightarrow (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{PD}\left(\operatorname{B}\left(P, j\right)\right))) \land 0 \le \operatorname{leftGap}\left(P\right) \land 0 \le \operatorname{rightGap}\left(P\right) \land (\forall (j: \operatorname{Fin}\left(n\right)), (2 \cdot \operatorname{rho}\left(P, j\right) \le \operatorname{total}\left(P\right) + \operatorname{sqrt}\left(\operatorname{leftGap}\left(P\right) \cdot \operatorname{rightGap}\left(P\right)\right)))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.free_feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With nonnegative gaps, the capacity is the square root of their product. The radius interval intersects the feasible radii exactly under the displayed balance condition. The radius given by the smaller of the capacity and total coupling attains feasibility.

**Theorem 1.8 (Free-phase realization dimension).**

$$(\forall (n: \mathbb{N}), ((\forall (P: \operatorname{Paths}\left(n\right)), ((\forall (d: \mathbb{N}), (((\exists (z: \operatorname{Fin}\left(n\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1)) \land (\exists (v: \operatorname{Vertex}\left(P\right) \to \mathbb{C}^{d}), (((\forall (i: \operatorname{Vertex}\left(P\right)), (\operatorname{norm}\left(v\left(i\right)\right) = 1)) \land \operatorname{gram}\left(v\right) = \operatorname{G}\left(P, z\right)))))))) \Leftrightarrow ((((\forall (j: \operatorname{Fin}\left(n\right)), (\operatorname{PD}\left(\operatorname{B}\left(P, j\right)\right))) \land 0 \le \operatorname{leftGap}\left(P\right) \land 0 \le \operatorname{rightGap}\left(P\right) \land (\forall (j: \operatorname{Fin}\left(n\right)), (2 \cdot \operatorname{rho}\left(P, j\right) \le \operatorname{total}\left(P\right) + \operatorname{sqrt}\left(\operatorname{leftGap}\left(P\right) \cdot \operatorname{rightGap}\left(P\right)\right)))) \land \sum_{j:\operatorname{Fin}\left(n\right)} (\operatorname{m}\left(P, j\right) + 1) + \operatorname{if}\left((\operatorname{leftGap}\left(P\right) = 0 \land \operatorname{rightGap}\left(P\right) = 0), 0, \operatorname{if}\left(\operatorname{sqrt}\left(\operatorname{leftGap}\left(P\right) \cdot \operatorname{rightGap}\left(P\right)\right) \le \operatorname{total}\left(P\right), 1, 2\right)\right) \le d))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.free_realization_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With two zero gaps the minimal residual rank is zero. With positive diagonal sum it is one if the capacity is attainable, and two if the capacity exceeds the total coupling. Choosing the smaller of the capacity and total coupling attains these bounds.

**Theorem 1.9 (Pair restrictions and global obstruction).**

$$((\forall (i: \operatorname{Fin}\left(3\right)), ((\forall (j: \operatorname{Fin}\left(3\right)), ((i < j) \Rightarrow (\operatorname{PD}\left(\operatorname{principalPair}\left(\operatorname{G}\left(\operatorname{adverse}, \operatorname{adversePhase}\right), i, j\right)\right)))))) \land \operatorname{leftGap}\left(\operatorname{adverse}\right) = \frac{17}{192} \land \operatorname{rightGap}\left(\operatorname{adverse}\right) = \frac{17}{192} \land \operatorname{abs}\left(\operatorname{W}\left(\operatorname{adverse}, \operatorname{adversePhase}\right)\right) = \frac{7}{48} \land (\forall (z: \operatorname{Fin}\left(3\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(3\right)), (\operatorname{abs}\left(z\left(j\right)\right) = 1))) \Rightarrow ((\frac{7}{48} \le \operatorname{abs}\left(\operatorname{W}\left(\operatorname{adverse}, z\right)\right) \land \neg (\operatorname{PSD}\left(\operatorname{G}\left(\operatorname{adverse}, z\right)\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.pairwise_positive_global_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three two-edge branches have attachment pairs (1/sqrt(3), 1/sqrt(3)), (3/4, 1/8), and (1/8, 3/4). At phases (1, -1, -1) each two-branch principal restriction is positive definite. The same assignment attains the lower radius bound 7/48, which exceeds the full residual capacity 17/192.

**Theorem 1.10 (Complex phases and real signs).**

$$((\forall (j: \operatorname{Fin}\left(3\right)), (\operatorname{abs}\left(\operatorname{cubePhases}\left(j\right)\right) = 1)) \land \operatorname{PSD}\left(\operatorname{G}\left(\operatorname{uniform}, \operatorname{cubePhases}\right)\right) \land \operatorname{rank}\left(\operatorname{G}\left(\operatorname{uniform}, \operatorname{cubePhases}\right)\right) = 3 \land (\forall (w: \operatorname{Fin}\left(3\right) \to \mathbb{C}), (((\forall (j: \operatorname{Fin}\left(3\right)), (w\left(j\right) = 1 \lor w\left(j\right) = -1))) \Rightarrow (\neg (\operatorname{PSD}\left(\operatorname{G}\left(\operatorname{uniform}, w\right)\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.uniform_complex_rank_three_no_real_signs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All six attachment moduli are 1/sqrt(3). The phases (1, omega, conjugate(omega)), with omega = (-1 + i sqrt(3))/2, cancel the resultant. Both residual diagonals are zero. Each real sign assignment gives a nonzero sum of three signed terms, so it fails positivity.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.attainable_radius_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.feasible_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.free_feasible_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.free_realization_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.pairwise_positive_global_impossible`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.rank_cases`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.rank_eq_add_residual`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.realization_iff`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.stacked_schur`
- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/WeightedParallelPathGram.uniform_complex_rank_three_no_real_signs`
- Dependency: [D5/S3/Geometry/Polygons/BalancedPlanarClosure](../../../Geometry/Polygons/BalancedPlanarClosure.md)
- Dependency: [D5/S3/Quantum/Information/GramGeometry/WeightedCycleGram](WeightedCycleGram.md)
