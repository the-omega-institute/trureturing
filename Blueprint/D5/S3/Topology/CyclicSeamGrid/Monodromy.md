# Monodromy of a cyclic seam grid

## Abstract

One full traversal of a cyclic row coordinate recovers the seam action.

Let X be any type and n a natural number. A point is a pair in X times Fin(n+1). The map step(s) advances the row by one, applying the map s from X to X only on the transition from row n to row zero. The seam map may be arbitrary.

**Theorem 1.1 (One full traversal applies the seam exactly once).**

Lean statement: `D5/S3/Topology/CyclicSeamGrid/Monodromy.iterate_height`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/CyclicSeamGrid/Monodromy.iterate_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every starting point (x,k), the (n+1)-fold iterate of step(s) equals (s(x),k). From row zero, the first n steps advance without a seam crossing and the next step applies s. Every other starting row is reached from zero without crossing the seam. Commuting the two powers of the same map transports the equality to that row. This also covers height one.

**Theorem 1.2 (Reflection reverses the horizontal shift and detects order).**

Lean statement: `D5/S3/Topology/CyclicSeamGrid/Monodromy.reflection_order`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/CyclicSeamGrid/Monodromy.reflection_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take X to be the residue ring modulo m, with m greater than two, and let R be the full-height return for the seam s(u)=-u. Write H(u,k)=(u+1,k). At every point p=(u,k), R(H(R(p)))=(u-1,k) and R(H(p)) differs from H(R(p)). Equality of the two orders would force 2=0 in the residue ring, impossible because m exceeds two. Applying the full-height result twice gives R squared equal to identity. For the identity seam the return is identity and commutes with H.

**Theorem 1.3 (The row coordinate multiplies the seam period counts).**

Lean statement: `D5/S3/Topology/CyclicSeamGrid/Monodromy.return_period_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/CyclicSeamGrid/Monodromy.return_period_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite type X with decidable equality, the number of fixed points of the full-height return is the number of fixed points of the seam times n+1. The same equality holds for points of exact period two, meaning points moved by the seam but fixed by its square. Both counting identities follow by identifying the relevant sets of grid points with Cartesian products of horizontal period sets and all rows. For negation modulo four the horizontal fixed residues are zero and two, and the exact period-two residues are one and three, giving eight points of each kind at height four.

The statements describe finite-coordinate transport when X is finite and also apply to an arbitrary fiber X. Realizing a grid as a topological surface requires additional geometric information.

## References

- Truth anchor: `D5/S3/Topology/CyclicSeamGrid/Monodromy.iterate_height`
- Truth anchor: `D5/S3/Topology/CyclicSeamGrid/Monodromy.reflection_order`
- Truth anchor: `D5/S3/Topology/CyclicSeamGrid/Monodromy.return_period_counts`
