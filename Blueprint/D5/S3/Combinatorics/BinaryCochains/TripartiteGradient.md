# Gradients on a complete tripartite complex

## Abstract

A binary edge labelling between three nonempty vertex classes has zero curl on every triangle exactly when it is a gradient.

The vertices form three classes A, B and C, of any size. Edges join vertices of different classes, and a triangle takes one vertex from each class. All labels are bits, added modulo two.

The gradient d0 of a vertex labelling has on each edge the sum of its two end values, and the curl d1 of an edge labelling has on each triangle the sum of its three edge values.

The mathematics belongs to OmegaMath, and the theorem below applies its proof.

**Theorem 1.1 (Zero curl characterizes gradients).**

$$\left(\left(\operatorname{nonempty}\left(A\right) \land \operatorname{nonempty}\left(B\right)\right) \land \operatorname{nonempty}\left(C\right)\right) \Rightarrow {(\forall f, {(\forall a, b, c, \operatorname{d1}\left(f, a, b, c\right) = 0)} \Leftrightarrow {(\exists g, f = \operatorname{d0}\left(g\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinaryCochains/TripartiteGradient.zero_curl_iff_gradient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of two edge labellings means equality on every edge. The three classes must be nonempty: with an empty third class there is no triangle, and a labelling need not be a gradient.

This is Omega.BinaryCochain.closed_iff_gradient.

## References

- Truth anchor: `D5/S3/Combinatorics/BinaryCochains/TripartiteGradient.zero_curl_iff_gradient`
