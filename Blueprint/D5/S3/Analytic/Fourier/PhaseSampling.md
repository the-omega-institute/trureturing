# Fourier phases at unbounded sampling times

## Abstract

Lebesgue nullity of the convergence set of Fourier phases sampled at unbounded times.

**Theorem 1.1 (The convergence set has measure zero).**

Lean statement: `D5/S3/Analytic/Fourier/PhaseSampling.volume_phase_convergence_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Fourier/PhaseSampling.volume_phase_convergence_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an unbounded sequence of absolute real sampling times, the set of real frequencies where the complex Fourier character phases converge is Lebesgue null.

For each index, select a second index at least as large whose sampling time differs by at least the first index. Wherever the original phases converge, the quotient of the paired phases tends to one. On any bounded measurable portion of the convergence set, its integral tends to the measure by dominated convergence and tends to zero by the Riemann–Lebesgue lemma.

The radiation snapshot reconstruction needs a null exceptional set for the phases with exponent twice the product of frequency and sample time. Rescale the sampling times by the reciprocal of pi to use the Fourier character convention. [Radiation snapshot reconstruction](https://github.com/the-omega-institute/trureturing-experiments/issues/3365)

## References

- Truth anchor: `D5/S3/Analytic/Fourier/PhaseSampling.volume_phase_convergence_eq_zero`
