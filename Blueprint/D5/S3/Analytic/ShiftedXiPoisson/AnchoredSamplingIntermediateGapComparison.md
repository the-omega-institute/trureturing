# Comparison from scale three quarters to unit scale

## Abstract

Strict decrease of the attained normalized gap from scale three quarters

**Theorem 1.1 (Strict decrease of the attained coefficient on the closed interval).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison.gap_strictAntiOn_from_three_quarters`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison.gap_strictAntiOn_from_three_quarters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the anchored three-reading design with a common absolute error tolerance and multiplicity cap three, choose at each admissible scale an interior minimizer of the normalized cost and an interior minimizer of the extended quadratic-gap quotient about it. The attained quotient value strictly decreases on the closed interval [3/4, 1].

On the interval [3/4, 99/100], 128 rational cells enclose the actual two minimizers by sign tests. Factoring out the separation of the ratios from the cost and scale-partial differences yields rational enclosures without subtracting two independent cost bounds. The previously proved scale-dependent lower bound for the quotient and the negative mixed derivative then give a negative derivative for the fixed-ratio quotient in each cell.

The attained value at the later scale is bounded above by the quotient at the earlier minimizing ratio. Adjacent cells and the established comparison on [99/100, 1] share their endpoints, so their strict comparisons join. The remaining scales below 3/4 and above the earlier small-scale guarantee still require a comparison.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingIntermediateGapComparison.gap_strictAntiOn_from_three_quarters`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitComparison](AnchoredSamplingNearUnitComparison.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness](AnchoredSamplingUniqueness.md)
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWideGapComparison](AnchoredSamplingWideGapComparison.md)
