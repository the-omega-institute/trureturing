# Exact intervening plateaus and rational chord deletion

## Abstract

Exact intervening plateaus and rational chord deletion

**Theorem 1.1 (The scaled urn row obeys the rational polynomial deletion identity).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.delete_uniform`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.delete_uniform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any rational n > 3 and rational k, the polynomially normalized row is the k/n blend of the adjacent rows at n−1. This algebraic identity extends the physical interior integer deletion result, without asserting probabilities for nonphysical coordinates.

**Theorem 1.2 (Three exact intervening Pell knots attain consecutive rational urn optima).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.three_intervening_plateaus`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.three_intervening_plateaus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At upper lengths 54707, 769285, and 8255227, the existing strong plateau theorem and literal integer knot identities produce a shared probability law optimal for both consecutive rational urn hulls. No claim of exhaustive consecutive plateaus or physical signed-necklace transport is made.

**Theorem 1.3 (The exact total-variation gap is the chord slack of the starting law).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.exact_chord_tv_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.exact_chord_tv_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two mass-one count laws matching the target zero and one coordinates and nonnegative third coordinates, with slope S > 1 and the improved law on the zero-slack supporting face, the exact TV difference equals minus the chord evaluation of the starting law. This is a count-law identity under the displayed premises, not an analytic gap distribution theorem.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.delete_uniform`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.exact_chord_tv_gap`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.three_intervening_plateaus`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateaus](UrnThreeSamplePlateaus.md)
