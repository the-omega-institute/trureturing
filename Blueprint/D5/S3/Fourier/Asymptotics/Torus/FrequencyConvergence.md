# From Fourier coefficients to phase frequencies

## Abstract

Weak convergence of torus sampling laws and phase bins.

**Theorem 1.1 (The Fourier criterion for the Haar limit).**

Lean statement: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_iff_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_iff_fourier` (`✓ std3`). ∎

*Citation.* Markus Sobotnik (2020). *Schrödinger equation with generalized initial value*. DOI: [10.25365/thesis.61959](https://doi.org/10.25365/thesis.61959). URL: <https://utheses.univie.ac.at/thesis/54773>.

*Commentary.*

A family of probability measures on a finite-dimensional unit torus converges weakly to Haar probability exactly when every nonconstant character integral tends to zero. Trigonometric polynomials are dense in continuous observables. The probability integrals are uniformly bounded. Weak convergence tests the continuous characters directly. The source states the sequence criterion for compact abelian groups. The Lean proof gives its finite-torus form along arbitrary filters. The [book's phase calibration](https://github.com/the-omega-institute/trureturing-books/blob/8d58c18025a3d00244cc01287ca124d46f75f2d6/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md#L324-L339) uses these limits.

**Theorem 1.2 (The half-open arcs implement the floor label).**

Lean statement: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.eighthArc_iff_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.eighthArc_iff_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The image of the half-open interval [b/8, (b+1)/8) contains exactly the phases with integer label floor(8 fract(x)) equal to b.

**Theorem 1.3 (Joint eighth-circle bin frequencies).**

Lean statement: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_pairedArc`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_pairedArc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two-coordinate rectangles have Haar mass 1/64. Their boundaries have Haar measure zero, so weak convergence implies convergence of the bin masses.

**Theorem 1.4 (First-clock marginal frequencies).**

Lean statement: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_firstArc`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_firstArc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the first-coordinate probability laws converge weakly to circle Haar, the first coordinate has limiting bin mass 1/8 in each half-open arc.

**Theorem 1.5 (Limits for floor labels on real phase samples).**

Lean statement: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_floor_label_laws`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_floor_label_laws` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Project the real phase law modulo one. Suppose each nonconstant Fourier mode of the projected laws has integral limit zero. The floor labels of the two coordinates tend to the uniform law on 64 bins. Reading the first label twice gives limiting probability 1/8 on each diagonal pair and zero on every off-diagonal pair. See the [author's phase-calibration argument](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7437976266).

## References

- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.eighthArc_iff_floor`
- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_firstArc`
- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_floor_label_laws`
- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_iff_fourier`
- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_pairedArc`
