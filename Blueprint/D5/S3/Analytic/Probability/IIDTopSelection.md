# Sharp quantile formula for finite IID selection

## Abstract

The sharp expected weight of a budgeted selection from a finite independent sample with a common law.

**Definition 1.1 (Binomial rank probability).**

Lean statement: `D5/S3/Analytic/Probability/IIDTopSelection.rankTail`

*Formalization.* `D5/S3/Analytic/Probability/IIDTopSelection.rankTail` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a rank value u in the unit interval, the polynomial sums the binomial probabilities that fewer than k of n independent uniform competitors exceed u.

**Theorem 1.2 (Attained maximum under a fractional budget).**

Lean statement: `D5/S3/Analytic/Probability/IIDTopSelection.sharp_selection`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/IIDTopSelection.sharp_selection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Daniel Levy, Yair Carmon, John C. Duchi, and Aaron Sidford (2020). *Large-Scale Methods for Distributionally Robust Optimization*. URL: <https://proceedings.neurips.cc/paper_files/paper/2020/file/64986d86a17424eeac96b08a6d519059-Supplemental.pdf>.

*Commentary.*

The sample has n+1 independent, integrable, almost surely nonnegative real coordinates with a common law. For a natural budget k at most n+1, any almost-everywhere measurable selector with coefficients in [0,1] and total at most k almost surely has expected selected weight per coordinate bounded by the integral of the common quantile against the rank probability. Measurable coefficients attain this bound and take values zero and one with total exactly k at every sample point. The endpoints include selecting no coordinate and selecting the whole sample.

The finite weighted-sum bound applies pointwise, so the selector may depend on the entire sample. Ordering equal weights by index makes a measurable selection available on the original probability space. On an independent uniform product space the common quantile preserves weak order. Selecting the largest uniform coordinates therefore gives the same optimum even on quantile plateaux.

With one uniform coordinate held fixed, the count of larger competitors has the binomial law. Ties among the underlying uniforms have measure zero. Product integration yields the stated expectation. Integrability of the weights gives finite expectations for both the attaining selection and every feasible selector.

Levy, Carmon, Duchi and Sidford give the same quantile integral for bounded losses through the beta densities of the selected order statistics. The Lean theorem includes general integrable nonnegative laws and the zero budget.

## References

- Truth anchor: `D5/S3/Analytic/Probability/IIDTopSelection.rankTail`
- Truth anchor: `D5/S3/Analytic/Probability/IIDTopSelection.sharp_selection`
- Dependency: [D5/S3/Analytic/Probability/CompactQuantile](CompactQuantile.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/IntermediateCuts](../../Combinatorics/Graph/Graphon/IntermediateCuts.md)
- Dependency: [D5/S3/Quantum/PureState/PhaseRecordSpectralMemory](../../Quantum/PureState/PhaseRecordSpectralMemory.md)
