# The seven-axis obstruction at radius 15

## Abstract

Radius step 5040 can change the physical floor gap at radius 15 on seven axes.

**Theorem 1.1 (The two errors can differ).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen.refutes_radius_fifteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen.refutes_radius_fifteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the exact threshold cover with weights (8, 6, 5, 5, 4, 2, 2) and quota 18. At radius 15 the real score optimum is 15/2. The odd labels (15, 15, 13, 11, 9, 5, 5) attain grid score 5. Four row scores sum to twice the first label. A grid score of at least 7 forces that label to be 15, and the other row constraints rule out every odd choice for the second label. The floor gap is 1.

At radius 5055, odd labels attain grid score at least 2527. The same four rows bound the real optimum by 5055/2. The floor gap is 0.

The threshold cover is realized by a reachable wall-free rectangle with seven indexed bilateral axes and distance at least seven. Listing the complete exact cover transfers the two gaps to physical errors at the least attainable ticks for widths 16 and 5056. Every uniform odd-radius cutoff at most 15 would have to preserve this pair of errors.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/SevenAxisRadiusFifteen.refutes_radius_fifteen`
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/AxisScoreBounds](AxisScoreBounds.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores](RealAxisScores.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/GroupedRounding/UniformOddRadiusPeriod](UniformOddRadiusPeriod.md)
