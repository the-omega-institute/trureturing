# Weighted two-row frame projections and irrational trace obstruction

## Abstract

NineCpsdWeightedPair

Kernel-checked actual real finite matrix endpoints for the order-nine CPSD nonclosure proof. The two-row construction supplies PSD symmetric projection pairs with weights 1,1 and 1,5/4, on the required row-budget ranges. The independent finite matrix trace theorem excludes the irrational weighted scalar sum for any nonempty finite set of idempotents. The full alternating assembly, Gram extraction and nonclosure remain the written proof and exact replay.

**Theorem 1.1 (firstNorm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.firstNorm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.firstNorm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first radical column has its prescribed exact squared norm.

**Theorem 1.2 (secondNorm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.secondNorm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.secondNorm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unnormalized second radical column has its prescribed exact squared norm.

**Theorem 1.3 (outerSymm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerSymm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerSymm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual rank-one outer matrix is symmetric.

**Theorem 1.4 (outerPos).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerPos`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerPos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual rank-one outer matrix is positive semidefinite.

**Theorem 1.5 (outerSquare).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerSquare`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerSquare` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squaring a rank-one outer matrix multiplies it by the exact vector squared norm.

**Theorem 1.6 (rowSum).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.rowSum`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.rowSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two radical outer matrices sum to the literal prescribed diagonal, with exact cancellation of the cross term.

**Theorem 1.7 (weightedPair).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.weightedPair`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.weightedPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalizing the second outer matrix gives two symmetric PSD idempotents whose weighted sum is the actual two-row diagonal.

**Theorem 1.8 (normalPair).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.normalPair`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.normalPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit-weight pair exists for every first-row budget between zero and two.

**Theorem 1.9 (highPair).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.highPair`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.highPair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The 1 and 5/4 pair exists for every first-row budget between zero and one, with second row 9/4 minus the budget.

**Theorem 1.10 (integerTraceOfIdempotent).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.integerTraceOfIdempotent`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.integerTraceOfIdempotent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matrix trace of an actual finite idempotent equals an integer rank, using its linear-map range projection.

**Theorem 1.11 (irrationalWeightedSumImpossible).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdWeightedPair.irrationalWeightedSumImpossible`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdWeightedPair.irrationalWeightedSumImpossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal five-idempotent equation with integer coefficients 4,4,4,4,5 and scalar 8+t/2 is impossible at irrational t in every nonempty finite matrix size.

## References

- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.firstNorm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.highPair`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.integerTraceOfIdempotent`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.irrationalWeightedSumImpossible`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.normalPair`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerPos`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerSquare`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.outerSymm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.rowSum`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.secondNorm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdWeightedPair.weightedPair`
