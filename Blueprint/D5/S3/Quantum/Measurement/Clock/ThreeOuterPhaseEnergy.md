# A sharp bound on dark-port energy imbalance

## Abstract

How different can the two dark Fourier ports be for three classical path phases?

**Definition 1.1 (Three outer paths).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.Triple`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.Triple` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A single realization assigns a complex phase to each labeled outer path. The theorem requires all three magnitudes to be one.

**Definition 1.2 (Bright Fourier amplitude).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.mean`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.mean` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coherent mean m is the sum of the three complex phases divided by three.

**Definition 1.3 (Conjugate Fourier ports).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.dark`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.dark` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The parameters +1 and −1 select the two conjugate characters of the cyclic group of order three. Each transform uses the factor one third, so the squared moduli of all three coefficients sum to one for unit phases.

**Definition 1.4 (Root-mean-square port amplitude).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.rms`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.rms` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With finite nonnegative shot weights, the square of the reported value is the weighted sum of the port intensities. For probability weights these are ensemble averages. The bound also holds at other total weights.

**Theorem 1.5 (Optimal single realization and the finite-ensemble energy test).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.sharp` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *When can classical phase shifts reproduce a thermal four-path endpoint?*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/34849e5c675d985b9d0c472c891c6db44fd0912f/experiments/quantum-geometry/interior-clock-mass/tt-thermal-four-path.md>.

*Commentary.*

For unit phases let s and t be the dark amplitudes. The absolute difference between their magnitudes is at most 1−|m|. Their Fourier cofactor m²−st equals the product of the three phases times the conjugate of m. Its magnitude and Parseval give the bound.

Every radius x between zero and one is attained. Use the phases 1, c+id and c−id with c=(3x−1)/2 and d=√(1−c²). Their bright amplitude is x, and the two real dark amplitudes have opposite weak signs.

Let U and V be the weighted dark intensities and A the weighted squared mismatch between the mean and a fourth unit reference phase. The reverse triangle inequality in the weighted Euclidean space gives |√U−√V|≤√A. The four phases can be correlated within a shot. A single shot from the attaining family with reference one gives equality.

The four-path thermal experiment uses this as a necessary test for any classical ensemble. Its written cyclically symmetric endpoint construction also proves sufficiency under calibration of the reference phase. That reconstruction and the oscillator dynamics belong to the experiment.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.Triple`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.dark`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.mean`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.rms`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/ThreeOuterPhaseEnergy.sharp`
