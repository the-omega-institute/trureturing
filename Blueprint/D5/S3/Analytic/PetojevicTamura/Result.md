# Prime density for bounded finite-defect Collatz invariance

## Abstract

Prime density for bounded finite-defect Collatz invariance.

**Theorem 1.1 (One cutoff for every eligible set).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Result.problem144Original`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Result.problem144Original` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

The shortcut map T sends even n to n/2 and odd n to (3n+1)/2. Fix a natural cutoff K and a positive real tolerance ε. There exists a real X at least 2 such that, for every real x at least X and every set G of positive integers, if the symmetric difference of G and the inverse image of G under T is finite and its maximum is at most K, then discrepancy G x is strictly less than ε. The empty defect has maximum zero.

Petojević–Tamura, Theorem 12.53, gives the mathematical comparison using classical RH. The repository proof applies the frozen riemannHypothesis theorem in D5.S3.Zeros.GRH. In the Selberg estimate this locates each open-strip zero of the zeta function on the critical line.

**Theorem 1.2 (The limit in Problem 14.4).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Result.problem144OriginalSupremum`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Result.problem144OriginalSupremum` (`✓ std3`). ∎

*Resolves.* `Problems/petojevic-tamura-2026-collatz-prime-comparison` (proved) by `D5/S3/Analytic/PetojevicTamura/Result.problem144OriginalSupremum`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"petojevic-tamura-2026-collatz-prime-comparison","declaration_gid":"D5/S3/Analytic/PetojevicTamura/Result.problem144OriginalSupremum","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural K, the supremum of discrepancy G x over all sets G of positive integers with finite symmetric difference from their inverse image under T and with defect maximum at most K tends to zero as the real variable x tends to positive infinity. The empty defect has maximum zero. For real x and a set G of positive integers, discrepancy G x is the absolute difference between the number of primes in G at most the natural floor of x divided by the total number of primes at most that floor, and the number of positive members of G at most that floor divided by the real x.

The empty set is eligible. The uniform estimate bounds every eligible discrepancy by half of any given positive tolerance for all sufficiently large x.

## References

- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Result.problem144Original`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Result.problem144OriginalSupremum`
- Dependency: [D5/S3/Analytic/PetojevicTamura/Conditional](Conditional.md)
- Dependency: [D5/S3/Zeros/GRH](../../Zeros/GRH.md)
