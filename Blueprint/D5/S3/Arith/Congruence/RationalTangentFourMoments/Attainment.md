# Four harmonics on a radius-five circle

## Abstract

Every positive multiple of 2304 is attained by a conjugation-symmetric rational circle panel with four vanishing complex moments.

**Theorem 1.1 (Simultaneous attainment by a conjugation-symmetric table).**

$$N=2304m,\quad \sum_{j}w_{j}z_{j}^{k}=0\quad 1\leq k\leq4$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Congruence/RationalTangentFourMoments/Attainment.four_harmonics_attained` (`✓ std3`). ∎

*Citation.* Omega Unification authors (2026). *The smallest equal-weight rational phase table that cancels four harmonics has 2,304 entries*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7435175145>.

*Commentary.*

For each positive integer m, take ten integer pairs on the positive radius-five circle. Dividing both coordinates by five gives rational unit phases. The multiplicities are all positive and sum to 2304m. An involution of the ten index positions preserves the real coordinate and multiplicity and negates the imaginary coordinate.

The points (5,0) and (−5,0) carry 358m and 288m entries. Each member of (0,±5), (3,±4), (−3,±4) and (−4,±3) carries 204m, 300m, 225m and 100m entries respectively. An address is sampled uniformly from all entries, including repetitions.

For an integer pair (x,y), multiplying (u,v) by this pair gives (xu−yv,yu+xv). Starting at (1,0), the first four steps compute the real and imaginary power numerators. The weighted sums of both coordinates vanish at each of those orders for the displayed table with m equal to one. Multiplication of each weight by m multiplies each sum by m. The kth moment of the uniform address law is the weighted integer numerator sum divided by N times five to the kth power.

The frozen RationalTangentPanel.sharp_panel_size theorem supplies the converse. It applies after clearing rational coordinates to a common positive integer radius. It requires vanishing of the real and imaginary fourth-harmonic numerator sums. Together the two theorems determine precisely the positive table lengths that permit simultaneous cancellation through order four.

## References

- Truth anchor: `D5/S3/Arith/Congruence/RationalTangentFourMoments/Attainment.four_harmonics_attained`
