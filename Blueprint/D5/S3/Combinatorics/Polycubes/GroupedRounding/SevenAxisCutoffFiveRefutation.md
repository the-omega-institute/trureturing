# A seven-axis failure from radius five to radius nine

## Abstract

Every uniform physical cutoff for seven bilateral axes is at least six.

**Theorem 1.1 (No seven-axis physical cutoff is at most five).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation.refutes_cutoff_through_five`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation.refutes_cutoff_through_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take weights (10, 7, 3, 3, 3, 1, 1) and quota 19. The inclusion-minimal winning rows have masks 7, 11, 29, 19, and 99 in that order. They all require axis zero. Axis two is the exceptional pattern, with three changes along the row listing, while each other pattern changes at most twice.

The new required axis contributes its label to every row. With that label at radius r, the two optima each increase by r from the corresponding six-axis values. At radius five the real and grid optima are 5 and 3. At radius nine both attain 9. The floor gap changes from one to zero, so the finite-window criterion excludes a cutoff at most five.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisCutoffFiveRefutation.refutes_cutoff_through_five`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FiniteOddRadiusOnset](FiniteOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset](FourAxisOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionEventual](OddRadiusOneExceptionEventual.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
