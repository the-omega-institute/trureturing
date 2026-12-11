# Sedentariness at power-of-two orders

## Abstract

Two divisor classes determine the adjacency return of a power-of-two integral circulant.

**Definition 1.1 (Integral circulant).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.gcdGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.gcdGraph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

For positive order n and a finite set D of proper divisors of n, vertices u and v of the cyclic group are adjacent exactly when the gcd of n and the canonical representative of u minus v belongs to D.

**Theorem 1.2 (Fourier return amplitude).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.return_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.return_fourier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

For every positive order n, proper-divisor mask D, vertex u, and real time t, the diagonal adjacency return is the average over all frequencies j of the phases exp(itλⱼ), where λⱼ is the sum over d in D of the Ramanujan sums c(n/d,j).

**Theorem 1.3 (Classification and return bounds).**

Lean statement: `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.classify`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.classify` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

Let n = 2^k with k at least two and let D be any subset of its proper divisors. At each vertex of the integral circulant, the diagonal of the positive-sign adjacency exponential is sedentary exactly when n/2 and n/4 both belong to D or both lie outside D. In those cases the modulus is at least 1/2 for every real time. If membership differs, the return amplitude vanishes at time π/2 at every vertex. The classification includes the empty divisor set and disconnected graphs.

The normalized Fourier vectors give weight 1/n to each frequency at each vertex. The odd frequencies contribute half the weight. Frequencies congruent to two modulo four contribute a quarter. These two classes have the same eigenvalue when the divisor memberships agree. When they differ, at time π/2 the phase of every even frequency is the negative of the common odd phase.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.classify`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.gcdGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/IntegralCirculant/PowerTwoSedentariness.return_fourier`
- Dependency: [D5/S3/Arith/RoldanCirculantEnergyP2Q3](../../../Arith/RoldanCirculantEnergyP2Q3.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/GraphSpectra](../../../Quantum/Dynamics/CompleteGraphProducts/GraphSpectra.md)
