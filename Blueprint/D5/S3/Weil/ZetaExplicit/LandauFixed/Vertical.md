# Fixed-base limits on the vertical edges of the Landau rectangle

## Abstract

Fixed-base limits on the vertical edges of the Landau rectangle.

**Theorem 1.1 (The fixed-base right edge retains its resonant coefficient).**

Lean statement: `D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical.normalized_right_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical.normalized_right_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix real x>0 and c>1. Integrate x^s times the negative logarithmic derivative of zeta at s=c+it from height 1 to H and divide by H. The limit is the von Mangoldt value of x when x is a natural integer, and zero otherwise.

Integrate the absolutely convergent series at real part c term by term. After normalization, each frequency log(x)-log(n) has a vanishing average unless it is zero. The summable coefficient norms dominate the averages for H>=1. For x=n>0 the factors x^c and n^c cancel, leaving the Mangoldt value.

**Theorem 1.2 (The fixed-base left edge has zero average).**

Lean statement: `D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical.normalized_left_limit`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical.normalized_left_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix x>1. Integrate x^s times the negative logarithmic derivative of zeta at s=-1/4+it from height 1 to H. Divide by H to obtain a normalized integral that tends to zero.

The functional equation reflects the zeta term to real part 5/4. The normalized right-edge limit at reciprocal base 1/x is zero because 0<1/x<1. The logarithm has a sublinear integral by integration by parts. The tangent tends to a constant, which also averages to zero against the nonzero frequency log(x). The remaining terms decay and contribute zero after averaging.

## References

- Truth anchor: `D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical.normalized_left_limit`
- Truth anchor: `D5/S3/Weil/ZetaExplicit/LandauFixed/Vertical.normalized_right_limit`
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauLeftVertical](../LandauLeftVertical.md)
- Dependency: [D5/S3/Weil/ZetaExplicit/LandauRightVertical](../LandauRightVertical.md)
- Dependency: [D5/S3/Weil/ZetaPntBase/ZetaConj](../../ZetaPntBase/ZetaConj.md)
