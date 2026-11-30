# Cubic moments with uniform three-outcome marginals

## Abstract

Order-three correlation information at a fixed ternary transfer spectrum.

**Theorem 1.1 (Moments at fixed singular values).**

Lean statement: `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.moments_of_spectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.moments_of_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hewei Frederic Jia (2026). *Vacuum correlation measures as CFT partition functions*. DOI: [10.48550/arXiv.2611.34922](https://doi.org/10.48550/arXiv.2611.34922). URL: <https://arxiv.org/abs/2611.34922v1>.

*Commentary.*

For two uniform ternary marginals, the two nonconstant transfer singular values u and v fix the quadratic moment at 1 + u² + v². The cubic moment lies within u(u² + 3v²)/2 of 1 + 3(u² + v²). The bound follows by decomposing the centered table into zero-mean modes of the sum and difference coordinates modulo three.

**Theorem 1.2 (Spectrum of a uniform ternary joint law).**

Lean statement: `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.uniformJoint_has_physicalSpectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.uniformJoint_has_physicalSpectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hewei Frederic Jia (2026). *Vacuum correlation measures as CFT partition functions*. DOI: [10.48550/arXiv.2611.34922](https://doi.org/10.48550/arXiv.2611.34922). URL: <https://arxiv.org/abs/2611.34922v1>.

*Commentary.*

A nonnegative joint law with both ternary marginals uniform has a transfer Gram characteristic polynomial with roots 1, u² and v², where 0 ≤ v ≤ u ≤ 1.

**Theorem 1.3 (Exact range for joint laws).**

Lean statement: `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.uniformJoint_cubicMoment_iff_full`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.uniformJoint_cubicMoment_iff_full` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hewei Frederic Jia (2026). *Vacuum correlation measures as CFT partition functions*. DOI: [10.48550/arXiv.2611.34922](https://doi.org/10.48550/arXiv.2611.34922). URL: <https://arxiv.org/abs/2611.34922v1>.

*Commentary.*

The upper endpoint is 1 + 3(u² + v²) + u(u² + 3v²)/2. The lower endpoint allocates the joint-positivity budget to the two modes, starting with the mode of larger radius. Each value in the interval is attained by uniformly scaling those mode increments. The moments agree with the raw sandwiched Rényi moments of the corresponding diagonal bipartite states.

## References

- Truth anchor: `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.moments_of_spectrum`
- Truth anchor: `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.uniformJoint_cubicMoment_iff_full`
- Truth anchor: `D5/S3/Quantum/Information/Reconstruction/TernaryCubicTransfer.uniformJoint_has_physicalSpectrum`
