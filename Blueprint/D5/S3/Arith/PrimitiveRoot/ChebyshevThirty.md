# Chebyshev's unconditional thirty-period estimate

## Abstract

Chebyshev's unconditional thirty-period estimate

**Theorem 1.1 (An explicit lower bound at every positive integer).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/ChebyshevThirty.psi_nat_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/ChebyshevThirty.psi_nat_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set c=log(2)/2+log(3)/3+log(5)/5-log(30)/30. For every natural n at least one, psi(n) is at least c*n-5*(1+log(n)). No zero hypothesis is assumed. The existing floor_factorial_log_error supplies an absolute error at most 1+log(n) for each of the five factorial terms, including those whose scaled argument is below one. The factorial comparison follows from Lambda*zeta=log: its multiplier is m+floor(m/30)-floor(m/2)-floor(m/3)-floor(m/5), which is at most one by its period thirty. Nonnegativity of Lambda bounds the combination by psi(n). The n*log(n) and linear terms cancel exactly, leaving c*n. This is the classical Chebyshev factorial method; the theorem is an explicit repository formalization, without an originality claim.

**Theorem 1.2 (A rational lower bound).**

Lean statement: `D5/S3/Arith/PrimitiveRoot/ChebyshevThirty.coefficient_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimitiveRoot/ChebyshevThirty.coefficient_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient c is at least 921/1000. The proof directly uses the pinned Mathlib decimal enclosures for log(2), log(3) and log(5), after expanding log(30). This numerical helper is consumed by the principal triangular sum estimate.

## References

- Truth anchor: `D5/S3/Arith/PrimitiveRoot/ChebyshevThirty.coefficient_bounds`
- Truth anchor: `D5/S3/Arith/PrimitiveRoot/ChebyshevThirty.psi_nat_lower`
- Dependency: [D5/S3/Arith/LogConvolutionMassExpansion](../LogConvolutionMassExpansion.md)
