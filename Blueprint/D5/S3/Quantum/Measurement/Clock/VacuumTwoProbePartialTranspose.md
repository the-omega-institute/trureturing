# Two probes under a common coherent drive

## Abstract

When does a pair of balanced paths driven into a vacuum field give a negative partial transpose?

**Definition 1.1 (Normalized coherent-state path output).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.density`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.density` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each balanced product branch has amplitude one half. A path matrix entry contains the coherent-state attenuation from the squared displacement difference, the imaginary overlap phase b(kj−li), the controlled phase Φ(ij−kl), and the normalization one fourth.

**Definition 1.2 (A negative measurement direction).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.Negative`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.Negative` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A complex vector of four path amplitudes gives a strictly negative real quadratic expectation. For a Hermitian matrix this is equivalent to a negative eigenvalue.

**Theorem 1.3 (Fixed-drive and common-drive thresholds).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.classification`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.classification` (`✓ std3`). ∎

*Citation.* Yuuki Sugiyama, Akira Matsumura and Kazuhiro Yamamoto (2023). *Quantum uncertainty of gravitational field and entanglement in superposed massive particles*. DOI: [10.1103/PhysRevD.108.105019](https://doi.org/10.1103/PhysRevD.108.105019). URL: <https://arxiv.org/abs/2308.03093>.

*Commentary.*

Let N and M be the two nonnegative vacuum displacement norms squared and let a+ib be their inner product. The Gram condition is a²+b²≤NM. The partial transpose of the complete path output has a negative direction exactly when sin²(Φ/2)+sinh²(a/2)>sinh(N/2)sinh(M/2). Equality permits zero eigenvalues.

The second-path transpose is the existing bipartite matrix operation. A diagonal phase removes b after transposition. Even and odd combinations of the two reversed bit strings express the expectation of every complex vector as two Hermitian quadratic forms. The proof tests each sector with arbitrary vectors and treats a vanishing diagonal directly. The fixed-scale result reproduces the spectral sign in Sugiyama, Matsumura and Yamamoto, Appendix A.

Scaling both drive amplitudes by √t multiplies all five model parameters by t. Some positive t gives a negative direction exactly when Φ²+a²>NM. Positive Taylor coefficients of cosh bound the response at every scale when the inequality fails. The first derivatives of sin and sinh at zero supply an interval of weak positive drives when it holds.

The matrix assumes an initially balanced separable pair, a vacuum mediator, prescribed coherent displacements and deterministic controlled phase. Mapping quadrupole histories into those five parameters is an additional physical calculation. The chamber supplies this application in the section on unequal pulses.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.Negative`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.classification`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose.density`
