# Exact even-sign noise thresholds

## Abstract

Exact even-sign noise thresholds.

**Definition 1.1 (Even-sign source effects).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.effects`

*Formalization.* `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.effects` (`✓ std3`).

*Citation.* Sumit Rout; Paweł Horodecki; Some Sankar Bhattacharya (2026). *Robust Certification of Non-projective Qubit Measurements without Inputs*. URL: <https://arxiv.org/abs/2611.33559v1>.

*Commentary.*

The four sign labels are the rows of (A30). The effect with local visibility t is one quarter of the sum of the identity and the Pauli combination of the signed lengths scaled by t.

**Theorem 1.2 (Exact singlet law).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.born_eq_target`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.born_eq_target` (`✓ std3`). ∎

*Citation.* Sumit Rout; Paweł Horodecki; Some Sankar Bhattacharya (2026). *Robust Certification of Non-projective Qubit Measurements without Inputs*. URL: <https://arxiv.org/abs/2611.33559v1>.

*Commentary.*

For every triple a, any real local visibility scalars x and y, source visibility v in [0,1], and pair of four-outcome labels, the Born law equals the target probability at visibility vxy. Its numerator is one minus vxy times the signed sum of squared lengths and the denominator is sixteen.

**Theorem 1.3 (Normalized source POVM).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.source_measurement`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.source_measurement` (`✓ std3`). ∎

*Citation.* Sumit Rout; Paweł Horodecki; Some Sankar Bhattacharya (2026). *Robust Certification of Non-projective Qubit Measurements without Inputs*. URL: <https://arxiv.org/abs/2611.33559v1>.

*Commentary.*

For positive squared lengths that sum to one and source visibility in the closed unit interval, the four effects at local visibility one are positive semidefinite and sum to the identity. Their joint probability on the noisy singlet is one minus the visibility times the signed sum of the squared lengths, divided by sixteen.

**Theorem 1.4 (Agreement at the branch boundary).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.branch_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.branch_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If twice the length of coordinate k equals the sum S of all three lengths, the triangle and dominant expressions coincide.

**Theorem 1.5 (Attainment by edge measurements).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.threshold_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.threshold_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive lengths with twice every length at most S, independently mixed edge PVMs on the ideal singlet give the target at 2/S squared. The dominant construction for coordinate k gives the target at the reciprocal of a(k) squared plus (S minus a(k)) squared. Each of the two edges of a given type receives half the corresponding type weight.

**Theorem 1.6 (Exact critical visibility).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.exact_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.exact_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all positive triples and nonnegative v, the target is realizable exactly for v at most 2/S squared in the triangle regime. For every coordinate k with twice its length at least S, it is realizable exactly for v at most the reciprocal of a(k) squared plus (S minus a(k)) squared. The noise fraction is one minus the visibility.

**Theorem 1.7 (Zero and unit visibility).**

Lean statement: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.visibility_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.visibility_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive lengths with squared sum one, the target at zero visibility is realizable and the target at unit visibility is excluded.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.born_eq_target`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.branch_boundary`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.effects`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.exact_threshold`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.source_measurement`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.threshold_attainment`
- Truth anchor: `D5/S3/Quantum/Measurement/ProjectiveSimulation/EvenSign.visibility_endpoints`
- Dependency: [D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance](Covariance.md)
- Dependency: [D5/S3/Quantum/Schatten/DiagonalSingularValues](../../Schatten/DiagonalSingularValues.md)
