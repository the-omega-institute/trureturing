# Counting independent sets by the greatest selected valuation layer

## Abstract

The independence polynomial of the native zero-divisor graph on ℤ/(pʰq)ℤ has the sparse valuation-layer formula for distinct primes p and q and h ≥ 1.

**Theorem 1.1 (Counting independent sets by the greatest selected valuation layer).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/PrimePowerGraph.independencePolynomial_primePower_mul_prime`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/PrimePowerGraph.independencePolynomial_primePower_mul_prime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bilal Ahmad Rather (2026). *Combinatorial and analytic aspects of independence polynomials of zero divisor graphs*. DOI: [10.48550/arXiv.2606.04789](https://doi.org/10.48550/arXiv.2606.04789). URL: <https://arxiv.org/abs/2606.04789v1>.

*Commentary.*

The independence polynomial of the native zero-divisor graph on ℤ/(pʰq)ℤ has the sparse valuation-layer formula for distinct primes p and q and h ≥ 1.

Bilal Ahmad Rather gives the formula for p < q in Theorem 3.4 of arXiv:2606.04789v2 (printed p. 12). The Lean declaration extends it to distinct primes, including q < p, with p still the prime raised to h. [Theorem 3.4](https://arxiv.org/pdf/2606.04789v2#page=12)

The independent sets split into those avoiding the q-divisible layers and those with greatest selected q-divisible layer j. The layer is independent when 2j < h and a clique when h ≤ 2j. The compatible choices are counted by the valuation fibers.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroDivisor/Rather/PrimePowerGraph.independencePolynomial_primePower_mul_prime`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroDivisor/RatherProblemOne](../RatherProblemOne.md)
