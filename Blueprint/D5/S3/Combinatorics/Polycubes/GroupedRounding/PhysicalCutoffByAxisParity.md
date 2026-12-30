# A linear uniform cutoff by axis parity

## Abstract

The odd-radius comparison has a uniform cutoff linear in the number of bilateral axes.

**Theorem 1.1 (A uniform cutoff of twice the axis count plus two or four).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/PhysicalCutoffByAxisParity.physical_cutoff_by_axis_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/PhysicalCutoffByAxisParity.physical_cutoff_by_axis_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a natural number of bilateral axes k, a sufficient uniform cutoff is twice k plus four when k is odd and twice k plus two when k is even. The comparison uses a reachable target at distance at least k, an exact cover listed in full, and a designated occupied membership pattern that varies along the listing. Every other pattern changes at most twice. Each odd radius from the cutoff onward is compared to the radius four larger, using the respective least attainable ticks when both exist.

An ordinary axis contributes the radius to a pair price when it is present in both rows, minus one when absent from both, and zero when its membership differs. In each pair class, the least slope and then the least intercept select the minimum beyond a bound on the difference of intercepts. The four real score bounds become affine after this selection. Each grid layer also gives four affine bounds after moving the final division by four outside their minimum.

Every bound has nonnegative slope and nonpositive intercept. When comparing unequal slopes, the lower intercept bound is needed only for the larger slope. Each positive-slope grid bound has intercept at least minus twice k minus five. For odd axis counts the same bound and layer then attain the grid optimum from radius twice k plus five onward. Four steps of size four would change the real-minus-grid difference by at least eight if the slopes differed. The three-point gap bound at both endpoints rules this out. The first odd radius under the natural cutoff twice k plus four is twice k plus five. In even dimension, the two grid layers use the row-cardinality residues directly, so the positive-slope numerator intercepts are at least minus twice k minus three. The first odd radius is twice k plus three.

The resulting sufficient cutoffs leave the least cutoff in general dimension open.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/PhysicalCutoffByAxisParity.physical_cutoff_by_axis_parity`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual](OddRadiusOneExceptionEventual.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionResidueLoss](OneExceptionResidueLoss.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisOddOptima](SevenAxisOddOptima.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima](SixAxisAbsolutePairOptima.md)
