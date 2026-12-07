# Single-sheet radius and purity at critical retention

## Abstract

A fixed nonzero signed Bloch preparation has almost-sure radius extremes zero and one, and mean single-sheet purity one quarter.

**Definition 1.1 (Signed Bloch trajectory).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochOrbit`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochOrbit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a stream of acting rows J and an initial signed real vector v on the three axes, the trajectory starts at v. Its state at time n + 1 applies the critical signed Bloch beat with row J(n) to the state at time n.

**Definition 1.2 (Bloch radius).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochRadius`

*Formalization.* `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every signed real vector on the three axes, its radius is the square root of the sum of its three squared coordinates.

**Theorem 1.3 (Almost-sure radius and purity limits).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.critical_bloch_radius_and_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.critical_bloch_radius_and_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a prescribed previous row p and a signed initial vector v with v ≠ 0 and squared radius at most one. The first acting row is sampled under the row law following p. For almost every acting-row path, let R(n) be the Bloch radius and let P(n) = (1 + R(n)²)/4 be the single-sheet purity at time n. The upper and lower limits of R are 1 and 0, and the Cesàro mean of R² tends to 0. The upper and lower limits of P are 1/2 and 1/4, and the Cesàro mean of P tends to 1/4.

Squaring the signed orbit intertwines its update with the population orbit. Uniform row frequencies control the normalization and give the vanishing mean of R². Recurrence supplies arbitrarily late positive-band visits, and constant words on those visits push the orbit arbitrarily close to a pole. The square-root radius and affine purity then give the stated limits.

**Theorem 1.4 (The center is fixed on every path).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.center_fixed`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.center_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every acting-row stream and every natural time, the signed trajectory starting at the zero vector is the zero vector, its radius is zero, and its single-sheet purity is one quarter.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochOrbit`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.blochRadius`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.center_fixed`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius.critical_bloch_radius_and_purity`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalMean](CriticalMean.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Recurrence](Recurrence.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/Trials](Trials.md)
