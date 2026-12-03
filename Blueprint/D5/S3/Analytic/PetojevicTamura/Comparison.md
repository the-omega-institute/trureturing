# The finite-defect comparison from the discrete Selberg bound

## Abstract

The finite-defect comparison from the discrete Selberg bound.

**Definition 1.1 (Prime and integer fractions).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Comparison.discrepancy`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Comparison.discrepancy` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For a real x and a set G of positive integers, the discrepancy is the absolute difference between the fraction of primes at most the natural floor of x that belong to G and the number of positive members of G at most that floor divided by the real input x.

**Theorem 1.2 (Uniform estimates imply convergence).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Comparison.problem144Supremum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Comparison.problem144Supremum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

A set of positive integers is eligible at cutoff K if its symmetric difference with its inverse image under the shortcut map T is finite and has maximum at most K. The empty difference has maximum zero.

Suppose that for each natural K and each positive real ε there is one real X at least 2 such that for all real x at least X and all sets eligible at K the discrepancy is less than ε. For each fixed natural cutoff K, the supremum of the discrepancies over the eligible sets tends to zero as the real input tends to positive infinity.

The empty set supplies a nonnegative lower bound. A common bound at half the target tolerance supplies the eventual upper bound.

**Theorem 1.3 (The limit in Problem 14.4).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Comparison.problem144SupremumOfSelberg`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Comparison.problem144SupremumOfSelberg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

Assume SelbergSumBound, the discrete short-interval mean-square estimate for the von Mangoldt weight. A set of positive integers is eligible at cutoff K if its symmetric difference with its inverse image under the shortcut map T is finite and has maximum at most K. The empty difference has maximum zero. For each fixed natural cutoff K, the supremum of the discrepancies over the eligible sets tends to zero as the real input tends to positive infinity.

The signed-state survival estimate and the residue correspondence control the exceptional fraction. The dyadic sieve bounds its prime log weight. The Selberg estimate supplies the window variance, and the prime normalization removes the log weights.

## References

- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Comparison.discrepancy`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Comparison.problem144Supremum`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Comparison.problem144SupremumOfSelberg`
- Dependency: [D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound](Sieve/DyadicProgressionBound.md)
