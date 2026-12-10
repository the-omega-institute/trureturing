# Copy testing for the six readouts

## Abstract

Copy testing for the six readouts

**Theorem 1.1 (Positivity of the antisymmetric outcome).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_pos` (`✓ std3`). ∎

*Citation.* Artur K. Ekert, Carolina Moura Alves, Daniel K. L. Oi, Michał Horodecki, Paweł Horodecki, Leong Chuan Kwek (2002). *Direct Estimations of Linear and Nonlinear Functionals of a Quantum State*. DOI: [10.1103/PhysRevLett.88.217901](https://doi.org/10.1103/PhysRevLett.88.217901). URL: <https://arxiv.org/abs/quant-ph/0203016>.

*Commentary.*

The two-copy antisymmetric projector is a positive rejection effect.

**Theorem 1.2 (Positivity of the complementary outcome).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.accept_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.accept_pos` (`✓ std3`). ∎

*Citation.* Artur K. Ekert, Carolina Moura Alves, Daniel K. L. Oi, Michał Horodecki, Paweł Horodecki, Leong Chuan Kwek (2002). *Direct Estimations of Linear and Nonlinear Functionals of a Quantum State*. DOI: [10.1103/PhysRevLett.88.217901](https://doi.org/10.1103/PhysRevLett.88.217901). URL: <https://arxiv.org/abs/quant-ph/0203016>.

*Commentary.*

The complement of the antisymmetric projector is a positive acceptance effect.

**Theorem 1.3 (Exact swap rejection probability).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.reject_probability` (`✓ std3`). ∎

*Citation.* Artur K. Ekert, Carolina Moura Alves, Daniel K. L. Oi, Michał Horodecki, Paweł Horodecki, Leong Chuan Kwek (2002). *Direct Estimations of Linear and Nonlinear Functionals of a Quantum State*. DOI: [10.1103/PhysRevLett.88.217901](https://doi.org/10.1103/PhysRevLett.88.217901). URL: <https://arxiv.org/abs/quant-ph/0203016>.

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

For a nonzero Hermitian input, the raw contrast in each class equals its squared-entry weight. Their sum is the positive purity. Normalizing the contrasts recovers all six readings.

**Theorem 1.7 (A swap-test upper bound on the number of copies).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_copy_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_copy_upper` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Two-copy readouts and collective purity testing*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/f28cf1d1e0cbc0a08c5a1f4d63ce86aaa2a1b1c0/books/quantum-geometry/en/appendix-j.md?plain=1#L223-L230>.

*Commentary.*

The tensor product of the symmetric swap effects gives a binary measurement on two copies per pair. Its acceptance probability factors exactly and equals one on the null, including with zero pairs. On the spectral alternative the acceptance is at most (1 − eta/2) to the power of the number of pairs. The exponential relaxation gives the stated confidence threshold.

**Theorem 1.8 (A copy lower bound for every collective measurement).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_collective_copy_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SixMassCopyTesting.six_readings_collective_copy_lower` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *Two-copy readouts and collective purity testing*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/f28cf1d1e0cbc0a08c5a1f4d63ce86aaa2a1b1c0/books/quantum-geometry/en/appendix-j.md?plain=1#L223-L230>.

*Commentary.*

For every positive eta at most one half, one mixture of the pure null and an orthogonal projector works against every collective effect. Its acceptance is bounded below by the all-null contribution. When both errors are at most xi, for xi strictly between zero and one half, the finite-copy inequality yields the logarithmic bound. The simpler bound applies up to xi equal to one quarter.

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
