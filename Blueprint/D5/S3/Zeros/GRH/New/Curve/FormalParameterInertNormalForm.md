# Compact Theta Normal Form at Inert Primes

## Abstract

The compact theta normal form at inert primes at least five.

**Theorem 1.1 (A common formal parameter for the inert theta translates).**

Lean statement: `D5/S3/Zeros/GRH/New/Curve/FormalParameterInertNormalForm.exists_formal_parameter_inert`

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/GRH/New/Curve/FormalParameterInertNormalForm.exists_formal_parameter_inert` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Levent Alpöge with Claude (2026). *The Generalized Riemann Hypothesis for Dirichlet L-functions, in Lean 4 (compact edition)*. URL: <https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/README.md>.

*Commentary.*

Let d ≡ 7 modulo 8 be a prime, C a CM lattice for the field ℚ(√−d), and p ≥ 5 an inert prime with a fixed p-adic place. Put q = p². There are a scale ϖ of norm p^(−ρₚ), an integral scalar π of norm p⁻¹, and integral series S and E with S(0) = 0 and S − S^q = X + πE. A series T in the φ-series ring of C satisfies T(ϖX) = ϖS(X).

There are integral coefficients u₀ = 0, u₁ of norm one and u₂, an integral series R, and a zero-constant series ψ equal to u₀X² + u₁S^(p+1) + u₂S^(p+q) + πR. For every natural n prime to p, there are scalars N and κ of norms 1 and p^(1−1/(p−1)) respectively. For each y with ny in the lattice, the p-adic Taylor series of the degree-one twisted theta translate scaled by ϖ is exp(κψ)V evaluated at NX for some integral series V.

Write ξ(X) = ℘(X+t) − ℘(t) and φ(X) = (℘′(X+t) − a₁ξ(X))/2 for the marked point t and the lattice parameter a₁. The construction inverts the part of the p-adic Taylor series of φ whose degrees are 1 modulo q−1. The derivative estimate controls both retained coefficients and the divided remainder. The coefficient of ξ in degree p−1 supplies the norm lower bound in degree p+1 of the normalized congruence series. Together the bounds make u₁ a unit. Multiplication of the translated theta factors gives the factorization with the same ψ.

The prime bound is used in the exponent-two derivative estimate. The depth-pair estimates and the marked-prime operators have their own hypotheses.

## References

- Truth anchor: `D5/S3/Zeros/GRH/New/Curve/FormalParameterInertNormalForm.exists_formal_parameter_inert`
- Dependency: [D5/S3/Zeros/GRH/New/Curve/FormalParameter](FormalParameter.md)
- Dependency: [D5/S3/Zeros/GRH/New/Curve/FormalParameterInertCoefficient](FormalParameterInertCoefficient.md)
