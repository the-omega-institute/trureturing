# Absolute pair prices on six axes

## Abstract

At odd radii under the one-exception hypotheses, six-axis pair prices can be expressed using absolute labels.

**Theorem 1.1 (Absolute pair prices determine the real optimum).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima.root_free_real_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima.root_free_real_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a varying exceptional membership pattern. Every other occupied pattern changes at most twice along the given row listing.

For every regular pattern, agreement of two rows contributes the group size times the radius on the positive side or minus the group size on the negative side. Disagreement contributes zero. The three pair classes are indexed by whether each row contains the exceptional pattern.

The absolute exceptional label runs from its group size to that size times the radius. The optimum is the minimum of the flat bound, the two bounds at the label limits, and the average of the two opposing bounds.

**Theorem 1.2 (Both row-cardinality residues determine the grid optimum).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima.root_free_integer_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima.root_free_integer_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a row listing that covers every member of the family, subtract from the ordinary price in each residue the parity correction of each row. The row corrections account for the residue shift introduced by orientation at the first row. Integer clipping then uses the exceptional capacity at the odd radius. Twice the larger of the two clipped integer scores is the grouped optimum.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima.root_free_integer_optimum`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisAbsolutePairOptima.root_free_real_optimum`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/FourAxisOddRadiusOnset](FourAxisOddRadiusOnset.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionOptima](OneExceptionOptima.md)
