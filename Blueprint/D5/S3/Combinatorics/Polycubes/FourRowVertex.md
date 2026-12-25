# Half-integral vertices of signed score boxes

## Abstract

Quantize all extreme points of a signed affine score box with at most four rows.

**Theorem 1.1 (Half-integral vertices of signed score boxes).**

$$\operatorname{SignedBoxVertex}\left(x\right) \Rightarrow \exists z, t, \operatorname{IntegerDoubles}\left(x, z, t\right) \land (\operatorname{Integral}\left(z, t\right) \lor \operatorname{ThreeOddHalves}\left(x, z, t\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FourRowVertex.half_grid_vertex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite set of coordinates with integer lower and upper endpoints. There are between one and four rows, each with coefficients in {-1, 1}. The integer row offsets have common parity. A signed box vertex x is an extreme point of the set in which the score is bounded above by every affine row.

The integer witnesses z and t are the doubles of the box coordinates and score. Integral means t and all entries of z are even. ThreeOddHalves means t is odd and there are exactly three strictly interior coordinates, all with odd entries of z. Every other coordinate is an interval endpoint.

A displacement preserving the tight rows and the endpoint coordinates must vanish. Subtract a tight row to eliminate the score, then divide by two and orient each column to obtain an injective zero-one system on at most three coordinates. The right-hand side is integral. A nonsingular square minor has determinant of magnitude one or two. In the determinant-two case, a nonzero kernel vector modulo two has three odd entries. The adjugate identity gives z, and substitution in a tight row gives the parity of t.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FourRowVertex.half_grid_vertex`
- Dependency: [D5/S3/Combinatorics/Polycubes/EffectiveFillPeriod](EffectiveFillPeriod.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/ParityScoreRounding](ParityScoreRounding.md)
- Dependency: [D5/S3/Observer/Separation/FixedSkeletonWeightedInclusion/RowCertificates](../../Observer/Separation/FixedSkeletonWeightedInclusion/RowCertificates.md)
