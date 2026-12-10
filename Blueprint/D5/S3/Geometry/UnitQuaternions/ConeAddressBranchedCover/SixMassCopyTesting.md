# Copy testing for the six readouts

## Abstract

Copy testing for the six readouts

**Theorem 1.1 (Positivity of the antisymmetric outcome).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two-copy antisymmetric projector is a positive rejection effect.

**Theorem 1.2 (Positivity of the complementary outcome).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.accept_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.accept_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement of the antisymmetric projector is a positive acceptance effect.

**Theorem 1.3 (Exact swap rejection probability).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a trace-one matrix, the real Born weight of the antisymmetric effect is one half of one minus its purity.

**Theorem 1.4 (The class-resolved outcomes are positive).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_effect_positive`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_effect_positive` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Two-copy readouts and collective purity testing*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/f28cf1d1e0cbc0a08c5a1f4d63ce86aaa2a1b1c0/books/quantum-geometry/en/appendix-j.md?plain=1#L223-L230>.

*Commentary.*

Each sign projector compressed to a six-reading class is a positive effect.

**Theorem 1.5 (The resolved effects form a measurement).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_effects_sum_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_effects_sum_one` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Two-copy readouts and collective purity testing*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/f28cf1d1e0cbc0a08c5a1f4d63ce86aaa2a1b1c0/books/quantum-geometry/en/appendix-j.md?plain=1#L223-L230>.

*Commentary.*

Summing both signs over the six classes gives the identity on two copies.

**Theorem 1.6 (Reconstructing the six normalized readings).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_recovers_readout`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_recovers_readout` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Two-copy readouts and collective purity testing*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/f28cf1d1e0cbc0a08c5a1f4d63ce86aaa2a1b1c0/books/quantum-geometry/en/appendix-j.md?plain=1#L223-L230>.

*Commentary.*

At a density, the sum of all signed contrasts is positive. Dividing each class contrast by this sum gives its normalized readout.

**Theorem 1.7 (A swap-test upper bound on the number of copies).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_copy_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_copy_upper` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Two-copy readouts and collective purity testing*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/f28cf1d1e0cbc0a08c5a1f4d63ce86aaa2a1b1c0/books/quantum-geometry/en/appendix-j.md?plain=1#L223-L230>.

*Commentary.*

Testing independent pairs never rejects the exact null. On the spectral alternative it accepts with probability at most xi as soon as the number of pairs is at least twice the logarithm of one over xi divided by eta.

**Theorem 1.8 (A copy lower bound for every collective measurement).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_collective_copy_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_collective_copy_lower` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Two-copy readouts and collective purity testing*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/f28cf1d1e0cbc0a08c5a1f4d63ce86aaa2a1b1c0/books/quantum-geometry/en/appendix-j.md?plain=1#L223-L230>.

*Commentary.*

For every admissible eta and xi there is a physical mixed alternative, obtained from the pure null and an orthogonal projector, such that every admissible collective effect needs at least the logarithm of one over xi divided by four eta copies.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.accept_pos`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_pos`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_probability`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_effect_positive`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_effects_sum_one`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.signed_class_recovers_readout`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_collective_copy_lower`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_copy_upper`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCategoricalTesting](SixMassCategoricalTesting.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassLocalStability](SixMassLocalStability.md)
- Dependency: [D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassSharpnessWitness](SixMassSharpnessWitness.md)
- Dependency: [D5/S3/Quantum/Measurement/AdvantageQuantumNonSimulability](../../../Quantum/Measurement/AdvantageQuantumNonSimulability.md)
