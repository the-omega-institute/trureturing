# Normalized-resolvent energy remainder

## Abstract

A pointwise comparison for the two normalized resolvents of the Wu energy.

**Definition 1.1 (Hilbert–Schmidt norm).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.hsNorm`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.hsNorm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

The norm of a finite complex square matrix is its Frobenius norm.

**Definition 1.2 (Real trace).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.traceRe`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.traceRe` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

The real part of the ordinary complex matrix trace.

**Definition 1.3 (Relative resolvent).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.resolvent`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.resolvent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

The normalized resolvent of S is R(S)=(I+S)⁻¹.

**Definition 1.4 (First variation).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.firstVariation`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.firstVariation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For finite complex matrices S,T,B,C the linear term is 2 Re Tr(BᴴC)−Re Tr(BᴴSB)−Re Tr(BᴴBT).

**Definition 1.5 (Energy remainder).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.remainder`

*Formalization.* `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.remainder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Subtract the reference Re Tr(BᴴB) and the first variation from Re Tr((B+C)ᴴR(S)(B+C)R(T)).

**Theorem 1.6 (Actual directional derivative).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.hasDerivAt_energy_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.hasDerivAt_energy_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

For arbitrary finite complex S,T,B,C, simultaneously scale S,T,C by a real parameter t. The real trace Re Tr((B+tC)ᴴR(tS)(B+tC)R(tT)) has derivative at zero equal to the first variation.

**Theorem 1.7 (Pointwise remainder lower bound).**

Lean statement: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.remainder_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.remainder_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jinsong Wu (2026). *Sharp Logarithmic Sobolev Inequalities for q-Araki-Woods Ornstein-Uhlenbeck Semigroups*. DOI: [10.48550/arXiv.2610.33686](https://doi.org/10.48550/arXiv.2610.33686). URL: <https://arxiv.org/abs/2610.33686v1>.

*Commentary.*

Let S and T be Hermitian matrices of operator norm at most d, with 0 ≤ d ≤ 1/4. B and C are arbitrary complex square matrices on the same finite index set. The remainder is at least (1+d)⁻²‖C‖²_HS−4‖B‖_op‖C‖_HS(‖S‖_HS+‖T‖_HS)−‖B‖²_op(‖S‖²_HS+‖T‖²_HS). Both inverse translates are positive. The proof expands the exact trace remainder using R(S)−I+S=S²R(S) and its counterpart for T. It lower bounds the pure C term using the resolvent floors, keeps both positive second-order pure B terms, and bounds the remaining mixed traces by Hilbert–Schmidt Cauchy–Schwarz. In the normalization of companion theory §26, P=(cM₀+uI)⁻¹, Q=(M₀+uI)⁻¹, F(M)=JM−cMJ, S=cP^(1/2)YP^(1/2), T=Q^(1/2)YQ^(1/2), B=P^(1/2)F(M₀)Q^(1/2), and C=P^(1/2)F(Y)Q^(1/2). Physical substitution and integration are separate obligations.

## References

- Truth anchor: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.firstVariation`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.hasDerivAt_energy_zero`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.hsNorm`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.remainder`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.remainder_lower`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.resolvent`
- Truth anchor: `D5/S3/Quantum/Semigroups/WuRelativeEnergyBregman.traceRe`
