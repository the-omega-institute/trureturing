# Uniform prime comparison from the critical-line theorem

## Abstract

Uniform prime comparison from the critical-line theorem.

**Theorem 1.1 (Uniform comparison with explicit RH input).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Conditional.problem144ExpandedOfRH`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Conditional.problem144ExpandedOfRH` (`✓ std3`). ∎

*Citation.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

Given rh of type RiemannHypothesis, the following holds. Fix a natural cutoff K and a positive real tolerance ε. There exists a real X at least 2 such that, for every real x at least X and every set G of positive integers, if the symmetric difference of G and the inverse image of G under T is finite and its maximum is at most K, then discrepancy G x is strictly less than ε. The empty defect has maximum zero.

Petojević–Tamura, Theorem 12.53, gives this comparison. The explicit RH argument is used in SelbergPort.re_half to place each open-strip zero on Re ρ = 1/2. The production Result supplies this argument from the frozen riemannHypothesis theorem in D5.S3.Zeros.GRH.

## References

- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Conditional.problem144ExpandedOfRH`
- Dependency: [D5/S3/Analytic/PetojevicTamura/Comparison](Comparison.md)
