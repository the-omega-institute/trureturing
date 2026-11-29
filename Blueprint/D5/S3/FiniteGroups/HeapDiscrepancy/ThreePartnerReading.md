# Determining the base, old depth and remaining exponent

## Abstract

Can a single adjacent change identify an unknown primary factor?

In the four-coordinate primary carry family, count returning elements with three ordered commuting partners, allowing repetitions. The written count splits into a low part L and a high part H. An admissible increase of depth t to t+1 multiplies the high part by p, giving the ratio (L+pH)/(L+H). Its closed formula is defined for every natural base p at least two, including composite bases.

**Theorem 1.1 (Identification by one ratio).**

Lean statement: `D5/S3/FiniteGroups/HeapDiscrepancy/ThreePartnerReading.reading_injective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/ThreePartnerReading.reading_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational reading strictly between p−1 and p determines p. Write A=(p²+p+1)p^(2t), v=p^n, and z=A(v−1)/(A−1), where n is the positive remaining exponent. At fixed p the ratio is an injective fractional linear function of z. Since v<z+1<pv, neighboring powers identify n. For that n, the equation defining z identifies A and hence t. The original exponent is t+n. The group counting interpretation supplies the application at odd prime bases.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/ThreePartnerReading.reading_injective`
