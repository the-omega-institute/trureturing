# Sharp finite-exponent Bohr margin

## Abstract

The optimal linear-degree margin for the scalar Wu Bohr coefficients.

**Definition 1.1 (Bohr factor).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.B`

*Formalization.* `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.B` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

At exponent r, the factor at nonzero frequency v is sinh((1−1/r)v/2) divided by sinh(v/(2r)). At zero it is r−1.

**Definition 1.2 (Log ratio and endpoint time).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.G`

*Formalization.* `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.G` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

G(p,q,v) is the logarithm of B(q,v)/B(p,v). At cap β, the proposed endpoint time is G(p,q,β)/2 in the normalization of the physical degree semigroup.

**Definition 1.3 (Linear-degree margin).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.K`

*Formalization.* `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.K` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

K(p,q,v) is G(p,q,v) minus (1/p−1/q)v.

**Theorem 1.4 (Finite-degree bound).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.endpoint_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.endpoint_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For real 1 < p < q, β ≥ 0, ℓ ≥ 2 and absolute frequency 0 ≤ v ≤ ℓβ, G(p,q,v) ≤ ℓG(p,q,β)−(ℓ−1)K(p,q,β). The log ratio increases and its positive correction K decreases with nonnegative frequency.

**Theorem 1.5 (Damped quadratic coefficient).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.endpoint_quadratic_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.endpoint_quadratic_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Under the hypotheses of the finite-degree bound, half of B(p,v)−exp(−ℓG(p,q,β))B(q,v) is at least half of B(p,v)(1−exp(−(ℓ−1)K(p,q,β))). This is the scalar coefficient per squared KMS norm of a centered Hermitian Wick component in the undivided deficit. In the companion theory §25 the divided deficit has this coefficient divided by q−p. At zero cap the displayed inequality is an equality at v = 0.

**Theorem 1.6 (Large degrees at the cap frequency).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.margin_tendsto_at_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.margin_tendsto_at_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For real 1 < p < q and β ≥ 0, the quotient (ℓG(p,q,β)−G(p,q,ℓβ))/(ℓ−1) tends to K(p,q,β) as ℓ tends to infinity. At positive cap the exponentially decaying correction at ℓβ tends to zero. At zero cap the quotient is constant for ℓ unequal to one.

**Theorem 1.7 (Optimal constant over natural degrees).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.exact_margin_isGreatest`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.exact_margin_isGreatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For real 1 < p < q and β ≥ 0, K(p,q,β) is the greatest real c such that G(p,q,v) ≤ nG(p,q,β)−(n−1)c for all natural n ≥ 2 and all real 0 ≤ v ≤ nβ. Taking v = nβ and n tending to infinity forces c ≤ K(p,q,β).

**Theorem 1.8 (Optimal relative margin).**

Lean statement: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.exact_relative_margin_isGreatest`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.exact_relative_margin_isGreatest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For the same p, q and β, the greatest η for which the bound holds with c = ηG(p,q,β) is K(p,q,β)/G(p,q,β). The factor G(p,q,β) is positive. At β = 0 the relative margin is one.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.B`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.G`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.K`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.endpoint_bound`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.endpoint_quadratic_bound`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.exact_margin_isGreatest`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.exact_relative_margin_isGreatest`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate.margin_tendsto_at_cap`
- Dependency: [D5/S3/Entropy/RenyiCombining/ArimotoHyperbolic](../../Entropy/RenyiCombining/ArimotoHyperbolic.md)
