# Counted relative deformations of actual face paths

## Abstract

Finite path certificates count genuine triangles and allow free backtracking and stutters.

**Definition 1.1 (Finite counted certificates).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.Deformation`

*Formalization.* `D5/S3/Topology/QuantitativeFillings/CountedDeformation.Deformation` (`✓ std3`).

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Vertices are singleton faces of the given complex. Mathlib quiver paths store a proof of the actual edge face at every step, including repeated endpoints. A certificate is the finite contextual closure of stutter deletion, backtrack deletion and triangle replacement, with both directions allowed. Only a triangle with three distinct vertices costs one. The natural index adds under composition; intermediate path lengths have no bound.

**Theorem 1.2 (Free cancellation of a complete path).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.cancel`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/CountedDeformation.cancel` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Every finite path followed by its reverse contracts with zero genuine triangles. Induction removes the last edge and its reverse inside the remaining path context.

**Theorem 1.3 (A short comparison loop supplies a relative replacement).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.replace`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/CountedDeformation.replace` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

Let p and q have the same prescribed endpoints. If p followed by the reverse of q contracts using n genuine triangles, then p deforms to q with exactly that count. Insert the free reverse-q/q backtrack after p, apply the supplied contraction before q, and retain both endpoints. This is the relative replacement used when short member loops replace segments in a larger source path.

**Theorem 1.4 (Conjugating a loop preserves contraction cost).**

Lean statement: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.conjugate`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/QuantitativeFillings/CountedDeformation.conjugate` (`✓ std3`). ∎

*Citation.* Yotam Dikstein, Izhar Oppenheim, Inga Valentiner-Branth (2026). *Polynomial Swap Coboundary Expansion with Applications to LTCs and PCPs*. URL: <https://arxiv.org/abs/2611.16295v1>.

*Commentary.*

A contraction of a based loop can be placed between a path c and its reverse. The final c/reverse-c path cancels freely, preserving the original triangle count.

## References

- Truth anchor: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.Deformation`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.cancel`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.conjugate`
- Truth anchor: `D5/S3/Topology/QuantitativeFillings/CountedDeformation.replace`
- Dependency: [D5/S3/Topology/BarycentricGraphDistance](../BarycentricGraphDistance.md)
