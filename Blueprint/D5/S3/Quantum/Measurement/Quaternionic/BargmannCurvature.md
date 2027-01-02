# Quaternionic Bargmann cubic curvature and mixed channels

## Abstract

BargmannCurvature

**Theorem 1.1 (Strict cubic endpoint defect).**

Lean statement: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.strict_endpoint_defect`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.strict_endpoint_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive carrier slopes and a strictly positive middle Gram determinant force a strict endpoint defect at one of the two neighboring rows. The extrapolated first upper-support boundary and the nonzero middle weight are explicit hypotheses; the zero middle-weight branch and physical anchor reduction are separate written arguments.

**Theorem 1.2 (Literal relative quaternion mixed row product).**

Lean statement: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_mixed_row_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_mixed_row_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three one-flip cycle products multiply to minus the product of off-diagonal component masses times the unflipped cycle, using the protected firstRelative and secondRelative supplier.

**Theorem 1.3 (Signed adjacent product compatibility).**

Lean statement: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.mixed_adjacent_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.mixed_adjacent_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conjugation at the first row cancels the two minus signs and couples the three single-flip adjacent products to the unflipped adjacent product.

**Theorem 1.4 (Reference ray phase expansion).**

Lean statement: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_bargmann_phase`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_bargmann_phase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal relative component expansion in the reference gauge contains one squared conjugate phase; this algebraic endpoint alone is not the full written normalization or uniqueness theorem.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.mixed_adjacent_product`
- Truth anchor: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.strict_endpoint_defect`
- Truth anchor: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_bargmann_phase`
- Truth anchor: `D5/S3/Quantum/Measurement/Quaternionic/BargmannCurvature.supplier_mixed_row_product`
- Dependency: [D5/S3/Quantum/FourierCircuit/KramersCommonPhaseAutocorrelation](../../FourierCircuit/KramersCommonPhaseAutocorrelation.md)
