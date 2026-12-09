# The four low-prime characteristic roots

## Abstract

The four low-prime characteristic roots

**Theorem 1.1 (Soundness of the rational endpoint checker).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.endpoint_checker_root`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.endpoint_checker_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an integral parameter and a proposed rational bracket, the checker tests dyadic bounds, exponent bounds and two rational sums. The dyadic bounds force a positive parameter. For every 0 ≤ q < 1 the character series is continuous on the full nonnegative exponent half-line. The two signs dominate the infinite tail allowance, so the intermediate-value theorem supplies a real root strictly inside every accepted bracket.

**Theorem 1.2 (The four low-prime characteristic roots).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.certified_character_root`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.certified_character_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact rational intervals enclose a zero for each of the four damped Liouville series. All four proposed brackets pass the same checker on 96 terms. Its soundness theorem includes the infinite remainder.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.certified_character_root`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.endpoint_checker_root`
- Dependency: [D5/S3/Arith/GoldenResource/RobinRationalBasis](../../../../../Arith/GoldenResource/RobinRationalBasis.md)
- Dependency: [D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Coefficients](Coefficients.md)
