# Recovery with finitely many support gaps above a cut

## Abstract

Finite support gaps above a cut improve the ordinary tail distance bound.

**Theorem 1.1 (Ordinary-tail stability with mass-free gaps).**

Lean statement: `D5/S3/Analytic/Interpolation/SectorTimeGapPartition.tail_area_le_of_gap_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/SectorTimeGapPartition.tail_area_le_of_gap_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let two probability laws on [a,b] with a > 0 have first-transition survival functions differing by at most ε on [a,b]. The survival function of a law Q at t is the integral of max(1 − t/x, 0) against Q. Choose c in [a,b] and a nondecreasing partition of [c,b] with N intervals. Both laws give zero mass to the interior of each interval. Atoms may occur at the knots.

The integral over [a,b] of the absolute difference of the strict upper tails is at most (c−a)ε + c √((c−a) (2ε/a)) + 2 N b ε.

On [a,c], the energy bound for the inverse-weighted tails and Cauchy–Schwarz control the integral of their absolute difference. Above c the survival difference is affine on each gap. On a gap [l,r), its endpoint values bound the ordinary-tail area by (l+r)ε. The ordinary tail is the survival function plus the threshold times the inverse-weighted tail. Integrating this identity as an inequality gives the asserted bound.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/SectorTimeGapPartition.tail_area_le_of_gap_partition`
- Dependency: [D5/S3/Analytic/Interpolation/ProperTimeMomentStability](ProperTimeMomentStability.md)
