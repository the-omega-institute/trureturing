# The law of the full native path

## Abstract

Sample the addresses independently and uniformly from the 64 native choices. Observing the inverse product at the axis produces an infinite sequence of co-moving rows.

**Theorem 1.1 (The law of each finite observation).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.gateLaw_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.gateLaw_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every prior inverse permutation and row word, the probability that the first n observed rows match the word equals the prefix mass obtained by conditioning on the first address.

**Theorem 1.2 (Equality of path measures).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.coMovingRows_map_eq_rowLaw`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.coMovingRows_map_eq_rowLaw` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pushing the infinite product of uniform addresses through the co-moving row observation gives the conditional row law for the prescribed initial row. Agreement on finite cylinders determines this measure on the whole product space.

**Theorem 1.3 (Critical trajectories sampled by native gates).**

Lean statement: `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.critical_bloch_radius_and_purity_ae`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.critical_bloch_radius_and_purity_ae` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each nonzero signed vector in the Bloch ball and any prior permutation, almost surely the radius has lower and upper limits zero and one, and its squared Cesàro mean tends to zero. The corresponding single-sheet purity has lower limit one quarter, upper limit one half and mean tending to one quarter.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.coMovingRows_map_eq_rowLaw`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.critical_bloch_radius_and_purity_ae`
- Truth anchor: `D5/S3/Quantum/AURICOmega/LabelledQubit/UniformGateLaw.gateLaw_prefix`
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/CriticalRadius](CriticalRadius.md)
- Dependency: [D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount](NativeWordCount.md)
