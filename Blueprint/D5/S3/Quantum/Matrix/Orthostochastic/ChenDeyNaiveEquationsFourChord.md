# Actual order-four planar residual chord gluing

## Abstract

ChenDeyNaiveEquationsFourChord

This native component supplies the actual five-compatible-pair and paired-group reflection lift criteria for the positive real order-four naive question. Its inputs use the existing actual Birkhoff and signed-naive predicates. No positive finite chart classification is asserted by this module.

**Definition 1.1 (Actual real unit circle).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.OnUnitCircle`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.OnUnitCircle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

A point in the real plane has squared coordinates summing to one.

**Definition 1.2 (Actual affine unit-circle chord).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.OnChord`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.OnChord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The unit-circle point satisfies the affine equation with its two real coefficients and constant.

**Theorem 1.3 (An affine circle chord has at most two points).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordAtMostTwo`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordAtMostTwo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

A nonzero normal vector gives an injective transverse coordinate on its affine line; its square is fixed on the circle. Any three chord points have an equal pair.

**Theorem 1.4 (A compatibility star glues four affine chords).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordStarCommonPoint`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordStarCommonPoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Take three intersections with the central chord. Since it has at most two points, two coincide. The affine-form sum identity forces the fourth chord through the same point.

**Theorem 1.5 (Algebraic half-angle lift).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.circleHalfAngle`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.circleHalfAngle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Every actual unit-circle point has real doubled-angle coordinates of a unit pair, including the endpoint where the first square root vanishes.

**Theorem 1.6 (Equal planar Gram data imply simultaneous matching squares).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.planarGramSquares`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.planarGramSquares` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The exact determinant identity yields a common orientation or a coordinate reflection. An explicitly computed real rotation matches the four target squares.

**Definition 1.7 (Actual residual target chord).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChord`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChord` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

For each column of an orthogonal completion, the affine doubled-angle condition expresses the required third-row square.

**Theorem 1.8 (The four actual residual forms sum to zero).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordSum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Orthogonality of the two residual rows and the prescribed row sum give an exact affine identity at every real plane point.

**Theorem 1.9 (Common residual chord point gives a real lift).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordLift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordLift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The actual half-angle coordinates rotate the two complementary rows without changing the upper rows, giving every target square and an orthogonal matrix.

**Theorem 1.10 (Residual chord star at column zero gives lift).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordStarLift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordStarLift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

A common circle point follows from the star lemma and yields the actual orthostochastic conclusion.

**Definition 1.11 (Actual residual planar compatibility).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.ResidualCompatible`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.ResidualCompatible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The dot product in the last two rows of an orthogonal completion equals a signed sum of the original target radical products.

**Theorem 1.12 (Actual compatible columns have intersecting chords).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleResidualChords`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleResidualChords` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Equal remaining planar Gram matrices give one shared doubled-angle point using the original target magnitudes.

**Theorem 1.13 (Actual compatible pair star at column zero gives lift).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleStarLift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleStarLift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Use the real compatible-pair intersection lemma and the residual chord star completion.

**Theorem 1.14 (True column signs supply actual residual compatibility).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleOfColumnSigns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleOfColumnSigns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

With the two upper-row sign terms aligned, the true local column zero sum and actual orthogonal column inner product give the remaining planar dot product.

**Theorem 1.15 (The star gluing holds at any center).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordStarCommonPointAt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordStarCommonPointAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Relabel the four chord indices by a swap; the affine sum and intersections are preserved.

**Theorem 1.16 (A compatible star at any column gives real lift).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleStarLiftAt`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleStarLiftAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The actual orthogonal completion and positive residual mass at the center yield the actual lift.

**Theorem 1.17 (Actual orthonormal upper pair has an orthogonal completion).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.completeTopPair`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.completeTopPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Apply the finite-dimensional orthonormal basis extension to the two selected signed rows.

**Theorem 1.18 (Actual selected row witness completes orthogonally).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.completeNaiveTopWitness`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.completeNaiveTopWitness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The square-root upper row and the selected signed second row are orthonormal by the true naive sum and row norms; their actual signs are retained.

**Definition 1.19 (Chosen upper witness is compatible with an actual column witness).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.TopWitnessCompatible`

*Formalization.* `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.TopWitnessCompatible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The column signs are normalized at row zero and their row-one sign equals the selected upper-row relative parity.

**Theorem 1.20 (True compatible column star for the selected upper witness gives lift).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.topWitnessStarLift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.topWitnessStarLift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Complete the chosen upper rows and use true normalized column balances to supply every required residual compatibility.

**Theorem 1.21 (Five true compatible column pairs suffice).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.fiveCompatibleLift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.fiveCompatibleLift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

At most one exceptional pair is excluded. Choose a center distinct from its endpoints, giving a compatible star and a genuine orthostochastic lift.

**Theorem 1.22 (Paired residual chord reflection gluing).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.pairedChordReflection`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.pairedChordReflection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

The first paired group has zero second-coordinate coefficient sum. Its common point and the second group's common point lie on the same vertical line or the group forms cancel identically. In the first case choose a reflection; in the second case a cross intersection in either orientation suffices.

**Theorem 1.23 (Actual separately balanced upper pair and both internal compatibilities give lift).**

Lean statement: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.pairedTopWitnessLift`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.pairedTopWitnessLift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Justin Chen; Papri Dey (2023). *The 4 × 4 orthostochastic variety*. DOI: [10.1080/10586458.2021.1982427](https://doi.org/10.1080/10586458.2021.1982427). URL: <https://arxiv.org/abs/2001.10691>.

*Commentary.*

Construct two explicit orthogonal residual completions for the original and reflected second-group row signs. Their actual chord forms differ only by the second coordinate in that group. True cross-column naive witnesses provide one of the two possible orientations, and paired chord reflection gives a real lift.

## References

- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.OnChord`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.OnUnitCircle`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.ResidualCompatible`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.TopWitnessCompatible`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordAtMostTwo`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordStarCommonPoint`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.chordStarCommonPointAt`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.circleHalfAngle`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleOfColumnSigns`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleResidualChords`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleStarLift`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.compatibleStarLiftAt`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.completeNaiveTopWitness`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.completeTopPair`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.fiveCompatibleLift`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.pairedChordReflection`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.pairedTopWitnessLift`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.planarGramSquares`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChord`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordLift`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordStarLift`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.residualChordSum`
- Truth anchor: `D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourChord.topWitnessStarLift`
- Dependency: [D5/S3/Quantum/Matrix/ChenDeyNaiveEquationsFive](../ChenDeyNaiveEquationsFive.md)
