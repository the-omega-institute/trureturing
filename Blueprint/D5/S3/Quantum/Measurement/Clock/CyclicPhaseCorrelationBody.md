# Finite phase realization of the full cyclic correlation matrix

## Abstract

Which cyclic four-path correlation matrices arise from a finite law of ordinary unit phases?

**Definition 1.1 (Path amplitudes from the four port coefficients).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.synthesis`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.synthesis` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first coordinate is the quiet path. The remaining three Fourier columns are 1, ωʲ and ω⁻ʲ with ω=(−1+i√3)/2. The inverse rows carry the factor one third.

**Definition 1.2 (Transform both indices).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.physical`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.physical` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The port covariance A gives the actual path covariance S A S†. The kernel checks both inverse identities and the image of a coherent rank-one matrix.

**Definition 1.3 (Probability law of physical unit phases).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.Toroidal`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.Toroidal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite set of shots has nonnegative weights summing to one. Each shot has a unit complex amplitude at each of the four paths. Their weighted rank-one matrices must agree with the full target.

**Definition 1.4 (Measured cyclic endpoint).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.endpoint`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.endpoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quiet diagonal is one. The outer block has entries P+Uωⁱ⁻ʲ+Vωʲ⁻ⁱ. All outer-to-quiet coherences equal the same complex h; the reverse entries are conjugates.

**Theorem 1.5 (Necessary and sufficient population and coherence inequalities).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.classification` (`✓ std3`). ∎

*Citation.* The Omega Institute (2026). *When can classical phase shifts reproduce a thermal four-path endpoint?*. URL: <https://github.com/the-omega-institute/trureturing-experiments/blob/34849e5c675d985b9d0c472c891c6db44fd0912f/experiments/quantum-geometry/interior-clock-mass/tt-thermal-four-path.md>.

*Commentary.*

The matrix has a finite phase realization exactly if P,U,V are nonnegative, P+U+V=1, |h|²≤P and |h|≤P+√(UV). Both implications include zero populations and equality. The last condition can be tested with calibrated interference intensities.

For any physical phase law the port populations are averages of squared magnitudes. The unit-coefficient cofactor gives |m|≤|m|²+|s||t|. Weighted Cauchy–Schwarz gives both coherence bounds. The unit physical diagonal forces the three populations to sum to one.

After calibrating the phase of h, write H=|h|. If H≤P, mix the three Fourier characters and choose the relative sign of the quiet branch. If P<H, set x=(H−P)/(1−H), k=(1−H)/(1−x). Their ranges are 0≤x<1 and 0≤k≤1. Use the constant configuration with weight 1−k. The rest uses cyclic rotations of the three-phase pattern with real Fourier coefficients x,s,t where s+t=1−x and st=−x(1−x). The three rotations cancel all off-sector entries.

At fixed P and H the two dark intensities of this construction add to U+V and have product (H−P)². The assumed bound places U between these intensities. Mixing the pattern and its reflection gives both prescribed values exactly. Rotating only the quiet path restores the complex h. The classified object is the cyclic slice with a common reference coherence; arbitrary four-path correlation matrices have additional observable parameters.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.Toroidal`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.classification`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.endpoint`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.physical`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/CyclicPhaseCorrelationBody.synthesis`
