# Inclusive Abel expansions

## Abstract

Inclusive Abel summation gives the third prime-counting term and the fourth-scale integral remainder.

**Theorem 1.1 (Abel integral expansion).**

Lean statement: `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.T_two_terms_bigO`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.T_two_terms_bigO` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* PrimeNumberTheoremAnd contributors (2026). *PrimeNumberTheoremAnd -- Medium prime number theorem*. URL: <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/6a380f0c4658c04a420a9eb00b1ed62a1e3fde01>.

*Commentary.*

Write sⱼ(x) = x/(log x)ʲ and Jⱼ(x) for the integral of (log t)⁻ʲ from 2 to x. The integral T(x) of θ(t)/(t(log t)²) from 2 to x equals s₂(x) + 2s₃(x) + O(s₄(x)) as real x tends to infinity.

`D5/S3/Weil/PrimeNumberTheorem/MediumPNT.MediumPNT` gives a bound for ψ(x) − x that decays faster than every fixed reciprocal logarithmic power relative to x. The estimate for ψ − θ yields the same decay for θ(x) − x. Integrating the error gives T(x) − J₂(x) = o(s₄(x)). The recurrence for J leaves 6J₄(x) and a fixed endpoint term after subtracting s₂(x) + 2s₃(x). The bound J₄(x) = O(s₄(x)) gives the required remainder.

**Theorem 1.2 (Third term of the inclusive prime count).**

Lean statement: `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.primeCount_three_terms`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.primeCount_three_terms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* PrimeNumberTheoremAnd contributors (2026). *PrimeNumberTheoremAnd -- Medium prime number theorem*. URL: <https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/6a380f0c4658c04a420a9eb00b1ed62a1e3fde01>.

*Commentary.*

For real x tending to infinity, the real cast of Nat.primeCounting at the natural floor of x equals s₁(x) + s₂(x) + 2s₃(x) + o(s₃(x)).

For x at least two, inclusive Abel summation gives π(x) = θ(x)/log x + T(x). The theta error divided by log x is little-o of s₄(x). The coefficient of s₃(x) is the second term of T(x), and s₄(x) is little-o of s₃(x).

## References

- Truth anchor: `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.T_two_terms_bigO`
- Truth anchor: `D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion.primeCount_three_terms`
- Truth anchor: `D5/S3/Weil/PrimeNumberTheorem/MediumPNT.MediumPNT`
- Dependency: [D5/S3/Weil/PrimeNumberTheorem/MediumPNT](../../Weil/PrimeNumberTheorem/MediumPNT.md)
