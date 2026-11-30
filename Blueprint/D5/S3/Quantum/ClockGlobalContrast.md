# Sharp periodic clock contrast

## Abstract

The finite-dimensional maximum squared contrast of a capped covariant clock at a prescribed period.

**Theorem 1.1 (Attained global maximum at a prescribed positive period).**

$$\forall iota \in Type,\; [\operatorname{Fintype}\left(iota\right)] [\operatorname{DecidableEq}\left(iota\right)] \forall e \in iota \to \mathbb{R},\; \forall T \in \mathbb{R},\; 0 < T \Rightarrow \operatorname{IsGreatest}\left(\operatorname{Contrasts}\left(e, T\right), \operatorname{optimalContrast}\left(e, T\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/ClockGlobalContrast.isGreatest_trace_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kristina Giesel; Ashay Sathe (2026). *Relational open quantum systems: Master equations with interacting quantum clocks from microscopic models*. DOI: [10.48550/arXiv.2611.36434](https://doi.org/10.48550/arXiv.2611.36434). URL: <https://arxiv.org/abs/2611.36434v1>.

*Commentary.*

Let ι index a finite-dimensional complex energy eigenbasis and let e(i) be the angular energy E(i)/ℏ with ℏ > 0. Fix T > 0. Write the effect seed as A = I + Q with Q Hermitian and impose the spectral cap 0 ≤ A ≤ 2I, or equivalently positive semidefiniteness of I + Q and I − Q. The covariant orbit is U(t) A U(t)† with U(t) diagonal and entries exp(−it e(i)). Require T to be a period of the effect orbit and its average with respect to dt/T over [0,T] to be I.

Contrasts(e,T) is the set of real values Re Tr(Q²) over all these admissible Q. For Hermitian Q this is its squared Hilbert–Schmidt norm. For each distinct return phase z = exp(−iT e(i)), let N_z be the number of indices with that phase and M_z the largest multiplicity of an exact angular energy within that sector. The value optimalContrast(e,T) is the sum over z of 2 min(⌊N_z/2⌋, N_z − M_z). IsGreatest asserts both the bound for every admissible Q and attainment by an admissible Q.

ClockPeriodReduction.periodic_normalized_iff reduces the orbit constraints to vanishing between distinct return phases and identity compression of A on each exact-energy eigenspace. Within each phase sector, SharpClockSector gives the bound and attains it by swaps on disjoint pairs of unequal energies. The direct sum is admissible and its squared contrast adds across sectors.

Giesel–Sathe, Section IV.C, “Qubit clock coupled to a qubit system,” gives a dressed effect for the interacting two-qubit model and leaves the interacting periodic case for future work. The Lean theorem optimizes over all seeds satisfying the stated finite-dimensional constraints.

In the separate analytic two-qubit example, take ℏ, ω > 0 and ζ = √((ℏω)² + α²). At β = ℏω − ζ and 0 < ζ − ℏω < ℏω/4, the level 2ℏω and the zero doublet share a return phase at T = 2π/ω. The other energy level has a different return phase. Pairing 2ℏω with one zero-energy vector gives an alternative seed with contrast two. On that zero-energy input, the Born clock density is uniform and the square-root conditioning rule of Eq. (14), followed by tracing out the clock, gives time-dependent system coherence. The contrast theorem concerns the effect seed. The coherence calculation uses the two-qubit subsystem split and the specified conditional update.

## References

- Truth anchor: `D5/S3/Quantum/ClockGlobalContrast.isGreatest_trace_sq`
- Dependency: [D5/S3/Quantum/Measurement/FiniteDetectionDarkSpace](Measurement/FiniteDetectionDarkSpace.md)
