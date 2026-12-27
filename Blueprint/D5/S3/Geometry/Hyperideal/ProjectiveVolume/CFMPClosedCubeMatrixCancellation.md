# Normalized inverse Gram pair cancellation

## Abstract

Exact denominator cancellation in the normalized inverse Gram differential.

Let iota be any finite index type with decidable equality and K any field of characteristic zero. G and E are arbitrary square matrices on iota, v is any everywhere nonzero diagonal vector, and G has diagonal one. Write V=diagonal(v), Vi=diagonal(v^{-1}), C=VGV, P=-CEC, W=diagonal(P_ii/(2 C_ii)), Q=GVEVG, and Qd=diagonal(Q_ii). These named matrices are the literal let definitions in the Lean theorem; no symmetry, positivity or derivative estimate is assumed.

**Theorem 1.1 (Cancel both normalizing scales exactly).**

$$\forall G \in Matrix\left(iota, iota, K\right), E \in Matrix\left(iota, iota, K\right), v \in Function\left(iota, K\right),\; \left(\left(\forall i \in iota,\; value\left(v, i\right) \ne 0\right) \land \left(\forall i \in iota,\; entry\left(G, i, i\right) = 1\right)\right) \Rightarrow Vi\left(v\right) \cdot \left(P\left(G, E, v\right) - W\left(G, E, v\right) \cdot C\left(G, v\right) - C\left(G, v\right) \cdot W\left(G, E, v\right)\right) \cdot Vi\left(v\right) = 0 - Q\left(G, E, v\right) + \frac{1}{2} \cdot \left(Qd\left(G, E, v\right) \cdot G + G \cdot Qd\left(G, E, v\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeMatrixCancellation.normalized_inverse_cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Associativity gives P=-VQV. Unit diagonal of G gives C_ii=v_i^2, so W=-diagonal(Q_ii)/2; nonzero v and characteristic zero justify cancellation. Expand diagonal matrix products entrywise and cancel the two inverse diagonal factors. The exact resulting expression contains no reciprocal of a small Gram inverse diagonal. This is the algebraic cancellation in Lemma 4.1 of CFMP_CLOSED_CUBE_STIFFNESS_AND_TARGET_INVERSE.md. The derivative identification and operator/Frobenius norm estimates are separate written arguments.

## References

- Truth anchor: `D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPClosedCubeMatrixCancellation.normalized_inverse_cancellation`
