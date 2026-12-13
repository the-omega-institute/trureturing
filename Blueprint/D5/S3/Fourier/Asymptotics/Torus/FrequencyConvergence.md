# From Fourier coefficients to phase frequencies

## Abstract

Weak convergence of torus sampling laws and phase bins.

**Theorem 1.1 (Vanishing frequencies give the Haar limit).**

Lean statement: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_of_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_of_fourier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A family of probability measures on a finite-dimensional unit torus converges weakly to Haar probability when every nonconstant character integral tends to zero. Trigonometric polynomials are dense in continuous observables. Integrals against probability measures have operator norm at most one.

**Theorem 1.2 (The half-open arcs implement the floor label).**

Lean statement: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.eighthArc_iff_floor`

*Proof.* Machine-checked in Lean as `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.eighthArc_iff_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The image of the half-open interval from b/8 through (b+1)/8 contains exactly the phases with integer label floor(8 fract(x)) equal to b.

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

Measuring only the first coordinate gives the eight marginal frequencies 1/8.

## References

- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.eighthArc_iff_floor`
- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_firstArc`
- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_of_fourier`
- Truth anchor: `D5/S3/Fourier/Asymptotics/Torus/FrequencyConvergence.tendsto_pairedArc`
