# Four Phase Comparison Collisions

## Abstract

Exact integer separation of four registered phase labels.

**Theorem 1.1 (Six inequalities characterize pairwise distinct reports).**

Lean statement: `D5/S3/Quantum/AURICOmega/FourPhaseScalarCollision.distinct_reports_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FourPhaseScalarCollision.distinct_reports_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m and n be positive integers, and let A and B be arbitrary integers. Clear the common denominator m⁴ + n⁴ of the four relative phase labels. The integer scores are A(m⁴ + n⁴), −A(m⁴ + n⁴), and A(n⁴ − m⁴) ± 2Bm²n².

All four are distinct exactly when A and B are nonzero, Am² differs from both signs of Bn², and An² differs from both signs of Bm². Subtract each pair of scores, factor its difference, and cancel the nonzero powers of m and n and the common denominator. This proves both implications without a coprimality assumption.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FourPhaseScalarCollision.distinct_reports_iff`
