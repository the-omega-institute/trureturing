# A sharp four-hold vacuum phase bound

## Abstract

What phase difference must a resolved vacuum source leave after four holds of geometric loss?

**Definition 1.1 (Resolved positive-frequency modes).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.Spectrum`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.Spectrum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite nonnegative spectrum records the relative mode weights seen by one common loss and phase coupling. The half-angle coordinate r=cot(u/2) runs over r≥0 for u=ωΔ in (0,π]. Normalize by the measured mass C₀>0. Each line then has cosine t=(r²−1)/(1+r²) and sine 2r/(1+r²). Frequency-dependent changes of the relative coupling sign would change the cross-phase record.

**Definition 1.2 (Three measured cosine moments).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.Geometric`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.Geometric` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Loss Lₖ=−log Vₖ linear in k=0,…,4 gives zero real curvature moments at lags 1, 2 and 3. The cosine double- and triple-angle identities turn this into normalized expectations of t, t² and t³ equal to 0, 1/2 and 0.

**Definition 1.3 (Measured conditional phase).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.imbalance`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.imbalance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a vacuum line, the difference of the first two sine moments is sin u−sin(2u)=(1−2t) sin u. Its normalized spectral average is Im(C₁−C₂)/C₀, where Im Cₖ is one half the centered second difference of the unwrapped conditional phase. A direct phase linear in hold time cancels. Realizing a normalized weight w at an angle u>0 uses raw vacuum weight proportional to w/(1−cos u).

**Definition 1.4 (Three positive line weights).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.optimizer`

*Formalization.* `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.optimizer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let p be the root in [4,4.1] of p³−p²−9p−15=0, s=√(p²+2p+5), and let a<b be the roots of r²−sr+p=0. The optimal half-angle coordinates are 0,a,b. Their cosine values are approximately −1, −0.111369251 and 0.908918178. The corresponding normalized weights are approximately 0.235081628, 0.451016618 and 0.313901754. Quadratic interpolation gives these from the first two moments, and the cubic equation makes the third moment match.

**Theorem 1.5 (Least discrepancy and all equality cases).**

Lean statement: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Dimitris Bertsimas and Ioana Popescu (2005). *Optimal Inequalities in Probability Theory, A Convex Optimization Approach*. DOI: [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903). URL: <https://epubs.siam.org/doi/10.1137/S1052623401399903>.

*Commentary.*

The minimum is approximately 0.4409988995. Equality holds precisely when every function of the half-angle coordinate has the same expectation as in the displayed three-frequency spectrum. Splitting a line into repeated modes preserves its aggregated weight. For the lower bound use a cubic minorant P of (1−2t) sin u. Multiplying the gap by (1+r²)³ gives r(r²−sr+p)²(cr+h), with h=6/p² and c=(h+2)/(2s). Matching odd coefficients determines this certificate. Its even coefficients determine P, whose mean is fixed by the measured moments. Positivity forces every active optimal line onto a contact root. The proof covers arbitrary finite vacuum spectra on the calibrated half-band. For a common positive Gibbs inverse temperature the written pointwise inequality g(t)f(t)≥g(1/2)f(t), with g(t)=tanh(βℏ arccos(t)/(2Δ)), gives a scaled lower bound. The verified sharpness concerns vacuum. The pointwise certificate also integrates against Borel probability measures on the band as a written extension.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.Geometric`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.Spectrum`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.imbalance`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.optimizer`
- Truth anchor: `D5/S3/Quantum/Measurement/Clock/FourHoldVacuumExtremum.sharp`
