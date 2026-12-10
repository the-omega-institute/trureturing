# Connected integral skew coordinates

## Abstract

The marked orbit yields a connected integral skew matrix with the same normalized phase-one times between the source and marked vertices.

**Theorem 1.1 (The integral source component).**

Lean statement: `D5/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates.songIntegralCoordinateRealization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates.songIntegralCoordinateRealization` (`✓ std3`). ∎

*Citation.* Xingkun Song (2026). *Perfect state transfer on mixed graphs: complete classes and transfer times*. DOI: [10.48550/arXiv.2610.08333](https://doi.org/10.48550/arXiv.2610.08333). URL: <https://arxiv.org/abs/2610.08333v1>.

*Commentary.*

Song’s Lemma 5.5 gives a rational orthogonal change of coordinates. Here the stacked matrix J with rows Uᵀ and I − UUᵀ is an isometry that sends the rational marked columns U to the selected coordinate vectors and allows additional coordinates. The signed generator J A Jᵀ transports the exponential through J.

The source-component restriction and denominator clearing follow Song’s §5.3. The generator and its exponential preserve the source component. The phase-one entry at every marked arrival ensures each mark is in that component. Multiplying its restricted generator by a positive common denominator D produces an integral skew matrix with the same support and scales time by D. The marked amplitudes pass from the real exponential to the complex oriented walk with period scale 2π/(√d D).

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/SongRealization/IntegralCoordinates.songIntegralCoordinateRealization`
- Dependency: [D5/S3/Quantum/Dynamics/OrientedRegular/OrientedRegularTransfer](../OrientedRegular/OrientedRegularTransfer.md)
- Dependency: [D5/S3/Quantum/Dynamics/SongRealization/RationalOrbit](RationalOrbit.md)
