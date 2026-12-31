# Rank-four quadratic exposure and irrational zero rays

## Abstract

RationalCPRankFourExposure

The split form is positive on all pairings between distinct generator groups, while each rational two-plane has one actual irrational zero line. These facts identify every zero of the literal facet cone.

**Theorem 1.1 (Rational contact-plane span).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_span`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_span` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each group of two generators is a linear combination of its actual atom and conjugate companion.

**Theorem 1.2 (Positive semidefinite contact plane).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_nn`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_nn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every group vector has nonnegative quadratic value.

**Theorem 1.3 (Exact single irrational contact line).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_zero_line`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_zero_line` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A zero group vector is proportional to the actual irrational atom.

**Theorem 1.4 (Strict cross polarization).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_bil_strict`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_bil_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Positive generator coefficients from distinct groups force positive mutual bilinear value.

**Theorem 1.5 (Actual quadratic form is cone-copositive).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.copositive_on_cone`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.copositive_on_cone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The split form is nonnegative on every vector satisfying the actual facet inequalities.

**Theorem 1.6 (Complete real zero-ray classification).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.cone_zero_ray`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.cone_zero_ray` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every zero of the actual facet cone is zero or proportional to one of the nine listed atoms.

**Theorem 1.7 (Irrational line has no rational nonzero point).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_on_atom_zero`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_on_atom_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first two exact atom coordinates force a rational vector proportional to that atom to vanish.

**Theorem 1.8 (No rational nonzero exposed cone zero).**

Lean statement: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_zero_on_cone`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_zero_on_cone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every rational vector in the actual cone with zero quadratic value is zero.

## References

- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.cone_zero_ray`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.copositive_on_cone`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_bil_strict`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_nn`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_span`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.group_zero_line`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_on_atom_zero`
- Truth anchor: `D5/S3/LinearAlgebra/RationalCPRankFourExposure.rational_zero_on_cone`
- Dependency: [D5/S3/LinearAlgebra/RationalCPRankFourCone](RationalCPRankFourCone.md)
