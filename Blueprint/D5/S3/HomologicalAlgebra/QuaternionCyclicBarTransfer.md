# Cyclic evaluation and the doubled quaternion class

## Abstract

An integral bar relation transfers cyclic evaluation to the doubled quaternion cohomology class.

**Theorem 1.1 (An integral boundary with thirty-three terms).**

Lean statement: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.boundary4_transferCertificate`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.boundary4_transferCertificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let i = a and j = x in Mathlib's QuaternionGroup 2, and let Xi be the nine-term unnormalized cycle of BarnesWallQ8CohomologyDetector. The explicit integral four-chain transferCertificate has boundary twice Xi minus the cyclic chain whose four triples are (i, i raised to r, i), for r from zero through three. The certificate retains degenerate terms, so it is a relation in the unnormalized integral bar complex.

**Theorem 1.2 (Every additive cocycle obeys the transfer identity).**

Lean statement: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_Xi_evaluation`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_Xi_evaluation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every additive commutative group M and every function f from Q8 cubed to M satisfying f(b,c,d) - f(ab,c,d) + f(a,bc,d) - f(a,b,cd) + f(a,b,c) = 0 for all a,b,c,d, twice the integral pairing of f with Xi equals the sum of f(i, i raised to r, i) for r from zero through three. No normalization condition on f and no torsion assumption on M is required.

**Theorem 1.3 (A nonzero cyclic evaluation obstructs coboundaries).**

Lean statement: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_not_coboundary`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_not_coboundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every M and f as above, if the cyclic sum is nonzero, then for every two-cochain beta on Q8 with values in M, its trivial-coefficient inhomogeneous coboundary differs from twice f.

**Theorem 1.4 (Nonvanishing in Mathlib's group cohomology).**

Lean statement: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_class_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_class_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same hypotheses, twice cocycleClass f is nonzero in the third group cohomology of the trivial integer representation on M. The proof uses Mathlib's homology projection and its criterion for a zero class to obtain a coboundary, contradicting the cyclic evaluation. These are repository derivations using a standard bar differential; they do not establish a nonzero cyclic evaluation for a physical Barnes–Wall anomaly, or identify that anomaly with the candidate in Keller, Roberts and Roberts, arXiv:2411.13646v2, Conjecture 5.2.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.boundary4_transferCertificate`
- Truth anchor: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_Xi_evaluation`
- Truth anchor: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_class_ne_zero`
- Truth anchor: `D5/S3/HomologicalAlgebra/QuaternionCyclicBarTransfer.doubled_not_coboundary`
- Dependency: [D5/S3/HomologicalAlgebra/BarnesWallQ8CohomologyDetector](BarnesWallQ8CohomologyDetector.md)
