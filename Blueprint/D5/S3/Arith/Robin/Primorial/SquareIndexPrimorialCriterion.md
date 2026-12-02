# A square-index primorial criterion for RH

## Abstract

For either fixed sign, one eventual estimate on adjacent squarefree primorial scores at square-index primes is equivalent to the Riemann hypothesis.

**Definition 1.1 (One-sided primorial slope bound).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.SampledSlopeBound`

*Formalization.* `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.SampledSlopeBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The signed p² log(p) multiple of the literal slope is eventually bounded by a nonnegative constant times sqrt(p) log(p)² at primes of square index.

**Theorem 1.2 (Equivalence with the signed sampled theta bound).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.sampledSlopeBound_iff_sampledThetaBound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.sampledSlopeBound_iff_sampledThetaBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive coefficient in the slope comparison tends to one, and the O(log p) additive error is absorbed at the square-root logarithmic scale. This proves the implication in each direction for either fixed sign.

**Theorem 1.3 (Riemann hypothesis and the sampled Robin slope).**

Lean statement: `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.riemannHypothesis_iff_sampledSlopeBound`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.riemannHypothesis_iff_sampledSlopeBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Schoenfeld’s estimate gives the forward implication. Applying that implication to the repository’s frozen D5.S3.Zeros.GRH.riemannHypothesis gives the eventual bound for either sign. For the converse, the sampled theta control extends to real psi cutoffs and contradicts the corresponding signed power excursion from any zero strictly right of the critical line. The zeta functional equation reduces zero exclusion to that half of the strip.

## References

- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.SampledSlopeBound`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.riemannHypothesis_iff_sampledSlopeBound`
- Truth anchor: `D5/S3/Arith/Robin/Primorial/SquareIndexPrimorialCriterion.sampledSlopeBound_iff_sampledThetaBound`
- Dependency: [D5/S3/Arith/Robin/Primorial/PrimorialRobinSlope](PrimorialRobinSlope.md)
- Dependency: [D5/S3/Arith/Robin/Primorial/SquareIndexThetaSampling](SquareIndexThetaSampling.md)
- Dependency: [D5/S3/Weil/Mertens/Cryptids/Schoenfeld](../../../Weil/Mertens/Cryptids/Schoenfeld.md)
- Dependency: [D5/S3/Weil/Mertens/PsiPowerExcursions](../../../Weil/Mertens/PsiPowerExcursions.md)
- Dependency: [D5/S3/Weil/ZetaBridge/RightHalfStripRiemannReduction](../../../Weil/ZetaBridge/RightHalfStripRiemannReduction.md)
