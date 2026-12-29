# Unit planar additive gain classification

## Abstract

UnitAdditivePlanarLimit

**Definition 1.1 (Four planar unit-vector normalized Gram).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.UnitFourGram`

*Formalization.* `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.UnitFourGram` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Four scalar coordinate vectors retain their normalized gain coefficients and unit norms, including coincident and antipodal degeneracies.

**Theorem 1.2 (Only two additive unit planar gain patterns).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.unit_additive_four_patterns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.unit_additive_four_patterns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact scalar Gram-minor identities and their difference factorizations, plus unit antipodal coordinates at zero increments, leave only the patterns (1,0,1) and (0,1,0).

**Theorem 1.3 (Literal normalized four-contact limit classification).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.literal_unit_four_limit_patterns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.literal_unit_four_limit_patterns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Three actual normalized literal triangle sequences at unit threshold give the additive offdiagonal limits, then the unit Gram theorem classifies the consecutive gains. Actual angular atom selection is the separate written argument.

**Theorem 1.4 (Acute three-ray literal limit impossible).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.literal_acute_three_limit_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.literal_acute_three_limit_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a middle direction in the opposite endpoint cone, exact cosine inequalities contradict the additive limit of an actual normalized ordered triangle at unit threshold.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.UnitFourGram`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.literal_acute_three_limit_impossible`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.literal_unit_four_limit_patterns`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/UnitAdditivePlanarLimit.unit_additive_four_patterns`
- Dependency: [D5/S3/Quantum/Recovery/Projection/NormalizedGaugeBoundary](NormalizedGaugeBoundary.md)
