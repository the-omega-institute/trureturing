# Higman relation witnesses and marked curvature obstruction on literal flag paths

## Abstract

FlagHigman

The actual rank-colored incidence carrier, curved scalar face data, and projective path gain are inherited from CurvedFlagHolonomy and ProjectiveFlagPaths. We use the classical Higman least-prime proof (G. Higman, A Finitely Generated Infinite Simple Group, JLMS 26 (1951), DOI 10.1112/jlms/s1-26.1.61) to eliminate finite-order projective images. Native new content also records the actual triangular chain of path moves, proves the scalar matrix-valued discrepancy and exact integer boundary, and proves a marked commutator phase obstruction. The four relation contractions and commutator contraction are explicit proof data on the literal flag carrier; this module does not construct the particular full aspherical presentation complex or prove finite order of every complex unitary projective image. Finite-field image order is discharged without an extra premise. No approximation or historical-priority claim.

**Theorem 1.1 (all finite order trivial).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.all_finite_order_trivial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.all_finite_order_trivial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The least prime dividing the order of a nontrivial gain descends to a smaller prime in its predecessor; each gain in a squaring-conjugation family of individually finite order is therefore the identity.

**Definition 1.2 (HigmanWitness).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.HigmanWitness`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/FlagHigman.HigmanWitness` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four actual based flag loops with explicit literal triangle-move proofs of all four Higman squaring relations.

**Theorem 1.3 (marked gains trivial).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.marked_gains_trivial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.marked_gains_trivial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every marked projective loop in such a witness has gain one when its projective images have finite order.

**Theorem 1.4 (finite field marked gains trivial).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.finite_field_marked_gains_trivial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.finite_field_marked_gains_trivial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite matrix field, finite order in the genuine quotient of matrix units is automatic.

**Definition 1.5 (rawPathGain).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.rawPathGain`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/FlagHigman.rawPathGain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Ordered product of actual matrix units along the signed literal flag path, before passing to the scalar quotient.

**Definition 1.6 (IntegralMove).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.IntegralMove`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/FlagHigman.IntegralMove` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual triangle and backtrack move relation enriched by its accumulated oriented integer two-chain; each triangle move contributes its own unit triangular cell, inversions negate and compositions add.

**Theorem 1.7 (integral move gain).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.integral_move_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.integral_move_gain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every such move has exact full matrix transport discrepancy equal to the scalar evaluation of its recorded actual triangle chain.

**Definition 1.8 (commutatorPath).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.commutatorPath`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/FlagHigman.commutatorPath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal based path p q p inverse q inverse.

**Theorem 1.9 (higman torus phase).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.higman_torus_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.higman_torus_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two Higman witnesses at a shared literal vertex with finite-order projective images force scalar raw gains for the two marked loops; the recorded chain of any triangular contraction of their commutator has phase evaluation one.

**Theorem 1.10 (finite field higman torus obstruction).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.finite_field_higman_torus_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.finite_field_higman_torus_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nontrivial prescribed phase on the actual marked commutator contraction excludes all positive finite matrix widths over a finite field, without a separate finite-order premise.

**Definition 1.11 (pathInc).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.pathInc`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/FlagHigman.pathInc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Signed count of traversals of an actual rank-colored edge in a literal path.

**Theorem 1.12 (integral move boundary).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.integral_move_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.integral_move_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual signed edge boundary of the recorded integer triangle chain equals the difference of the two physical path counts.

**Theorem 1.13 (torus chain closed).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.torus_chain_closed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/FlagHigman.torus_chain_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A recorded commutator contraction automatically gives an edge-balanced integer triangular chain, since the commutator has zero signed traversal count.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.HigmanWitness`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.IntegralMove`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.all_finite_order_trivial`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.commutatorPath`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.finite_field_higman_torus_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.finite_field_marked_gains_trivial`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.higman_torus_phase`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.integral_move_boundary`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.integral_move_gain`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.marked_gains_trivial`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.pathInc`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.rawPathGain`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/FlagHigman.torus_chain_closed`
- Dependency: [D5/S3/Combinatorics/Probability/Topology/ProjectiveFlagPaths](ProjectiveFlagPaths.md)
