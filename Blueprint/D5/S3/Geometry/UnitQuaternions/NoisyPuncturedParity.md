# Sharp error bounds for the two spin pages

## Abstract

How much full-page information can remain when single-exposure deletions differ slightly?

Each route uses two fixed native bilateral gates. Write D for its weight minus the complementary route's weight. The variation after deleting coordinate i is one half of the sum of the absolute edge discrepancies D(x)+D(flipᵢ x), counting each edge fiber once. Reversing every selected gate preserves the complete relative rotations, so these are the variation measurements on the actual binary route charts.

**Theorem 1.1 (Even lengths control the full error and odd lengths control error modulo parity).**

$$noiseLaw(e, measured(e))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/NoisyPuncturedParity.noisy_punctured_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At even length, the complete signed total variation is at most the sum of the measured deletion variations. At odd length, multiply D by the full parity character and take a median c of the resulting route values. Such a median exists, and every such c bounds one half of the L1 distance from D to c times the parity character by one half of the same sum. Normalized examples with two and three exposures show that the universal constants one and one half are sharp.

Multiplying D by the parity character turns the deletion measurements into edge gradients. At even length the transformed discrepancy is opposite at antipodal vertices, and an opposite-corner path gives the bound. At odd length it is antipodally invariant. The nonconstant even Walsh modes have cube Laplacian eigenvalue at least four. Applying the spectral bound to characteristic functions and integrating the boundaries of the level sets around a median yields the L1 inequality. Each strict side of any median contains at most half the routes, including when the middle two values differ and the median ranges over an interval.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/NoisyPuncturedParity.noisy_punctured_parity`
- Dependency: [D5/S3/Geometry/UnitQuaternions/BilateralPuncturedParity](BilateralPuncturedParity.md)
