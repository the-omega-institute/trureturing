# Actual cube-zero cyclic reflection jet norm

## Abstract

Actual cube-zero cyclic reflection jet norm

**Theorem 1.1 (Finite multiplicative jets keep the residue product and add both log coordinates).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.jet_prod_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.jet_prod_readout` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact old normalized two-jet product identity is a live private helper; the finite product theorem computes all three coordinates simultaneously by induction.

**Theorem 1.2 (The full arithmetic p-cycle has no principal coordinate through degree two).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equal-residue product collapse from the original reflection norm calculation is consumed together with the normalized finite product theorem and the cancellation of the full arithmetic index sum.

**Theorem 1.3 (The full jet product equals the constant in an actual cube-zero algebra).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_actual`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A multiplicative evaluation into the literal commutative algebra with a cube-zero element transports the finite product identity.

**Theorem 1.4 (A ring action with first ramified correction realizes the arithmetic jet orbit).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_iterate`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_iterate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fixing the coefficient algebra and mapping the nilpotent parameter e to e plus C(c)e squared gives the explicit kth orbit by induction, rather than assuming the sequence of conjugate coefficients.

**Theorem 1.5 (The norm of the actual cyclic ring action collapses to the constant residue).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The true iterated ring action, nilpotent algebra realization, and finite product calculation give the complete p-fold norm. The field attachment must supply the cube-zero model and ring action; no WSS prime or global settlement is asserted.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_iterate`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.actual_rotation_norm`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_actual`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.cyclic_norm_coordinates`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ReflectionCyclicJetNorm.jet_prod_readout`
