# The uniform odd-radius cutoff for at most three axes

## Abstract

For at most three bilateral axes, the least uniform odd-radius cutoff is zero.

**Theorem 1.1 (Zero is the least uniform cutoff for at most three bilateral axes).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset.physical_cutoff_isLeast_iff_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset.physical_cutoff_isLeast_iff_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The uniform cutoff compares the physical floor discrepancy at odd starting radius r and at r+4 for all eligible complete cover listings. For k at most three, a natural cutoff is the least such cutoff exactly when it is zero.

Keep the original groups and their label intervals. Every cover row contains an inclusion-minimal row from the same cover. Group labels are nonnegative, so the contained row gives a score no larger than the original row. The minimal rows therefore impose all the necessary score bounds on that same label box.

The inclusion-minimal rows form an antichain of subsets of k axes. Sperner's theorem bounds its size by the middle binomial coefficient, which is at most three in this range. The signed parity rounding theorem loses at most one score unit on these rows. The same bound holds on every original row. Grid witnesses are feasible in the real box, so the floor of half the real-minus-grid score difference is zero.

The finite cutoff criterion transfers this equality to the physical discrepancy. The result leaves the least uniform cutoff for general axis count open.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SmallOddRadiusOnset.physical_cutoff_isLeast_iff_eq_zero`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual](OddRadiusOneExceptionEventual.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ParityScoreRounding](../ParityScoreRounding.md)
