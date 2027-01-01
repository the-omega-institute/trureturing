# Full nine-outcome alternating weighted projection assembly

## Abstract

NineCpsdAssembly

This module constructs the actual finite matrices on Fin q times Fin 2 for every coprime positive p<q. The coordinate embeddings are literal, the alternating pair supports are disjoint within each color, the rational remainder schedule gives each row the same budget, and the five basic projections sum with weights 1,1,1,1,5/4 to the scalar 2+p/(8q). The final nine outcomes are symmetric PSD idempotents, with three binary partitions and one ternary partition, all within-question orthogonal, and exact individual ranks q,q,q,q,q,q,q,q-p,p. The common-S recovery from an arbitrary Gram, rational Gram and rational factor lift, irrational limit and nonclosure remain the separately audited written proof.

**Theorem 1.1 (Embed gram).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.embedGram`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.embedGram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two distinct coordinate columns form an isometric embedding into the actual ambient matrix.

**Theorem 1.2 (Embed disjoint).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.embedDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.embedDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Embeddings whose selected coordinate pairs are disjoint have zero cross matrix product.

**Theorem 1.3 (Lift mul).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftMul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftMul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication of embedded two-row matrices preserves their original multiplication.

**Theorem 1.4 (Lift disjoint).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual matrices on disjoint coordinate pairs multiply to zero.

**Theorem 1.5 (Lift symm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftSymm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftSymm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Embedded symmetric matrices remain symmetric.

**Theorem 1.6 (Lift add).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftAdd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftAdd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate embedding preserves addition of two-row matrices.

**Theorem 1.7 (Lift smul).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftSmul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftSmul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate embedding preserves real scalar multiplication.

**Theorem 1.8 (Lift axis).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftAxis`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftAxis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An embedded two-row diagonal becomes the exact weighted sum of the two ambient axis matrices.

**Theorem 1.9 (Lift axis disjoint).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftAxisDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftAxisDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An embedded pair has zero product against an outside coordinate axis.

**Theorem 1.10 (Axis lift disjoint).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisLiftDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisLiftDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reverse ordered product of an outside axis and embedded pair vanishes.

**Theorem 1.11 (Axis symm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSymm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisSymm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual coordinate-axis projection is symmetric.

**Theorem 1.12 (Axis idem).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisIdem`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisIdem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual coordinate-axis projection is idempotent.

**Theorem 1.13 (Axis disjoint).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct coordinate-axis projections multiply to zero.

**Theorem 1.14 (Sum symm).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.sumSymm`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.sumSymm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite sum of symmetric matrices stays symmetric.

**Theorem 1.15 (Sum idem).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.sumIdem`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.sumIdem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite pairwise orthogonal family of idempotents has idempotent sum.

**Theorem 1.16 (Projection p s d).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projectionPSD`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projectionPSD` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual symmetric idempotent matrix is PSD.

**Theorem 1.17 (Proj lift).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projLift`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projLift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual coordinate lift of a symmetric idempotent is a symmetric idempotent.

**Theorem 1.18 (Proj sum).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projSum`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite pairwise orthogonal symmetric idempotent sum is a symmetric idempotent.

**Theorem 1.19 (Proj add).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projAdd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projAdd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of two orthogonal symmetric idempotents is a symmetric idempotent.

**Theorem 1.20 (Proj compl).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projCompl`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projCompl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement of a symmetric idempotent is a symmetric idempotent.

**Theorem 1.21 (Lo_ne_hi).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.lo_ne_hi`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.lo_ne_hi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.22 (Left_inj).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.left_inj`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.left_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.23 (Right_inj).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.right_inj`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.right_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.24 (Lo_inj).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.lo_inj`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.lo_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.25 (Hi_inj).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.hi_inj`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.hi_inj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.26 (Left_ne_last).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.left_ne_last`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.left_ne_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.27 (Right_ne_first).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.right_ne_first`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.right_ne_first` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.28 (Budget last).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetLast`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.budgetLast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The terminal special-row budget is exactly one.

**Theorem 1.29 (Budget left).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetLeft`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.budgetLeft` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every special pair uses its exact nonterminal modular budget.

**Theorem 1.30 (Budget bounds).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetBounds`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.budgetBounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every scheduled budget is between three quarters and one.

**Theorem 1.31 (Budget first).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetFirst`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.budgetFirst` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first special budget yields the exact initialization with the high-weight singleton.

**Theorem 1.32 (Budget transition).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetTransition`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.budgetTransition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The adjacent scheduled budgets differ by twice the drift and the actual high/low weight correction, including the unique terminal equality.

**Theorem 1.33 (Axis sum off diag).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOffDiag`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOffDiag` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.34 (Axis sum on).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOn`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.35 (Axis sum off).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.36 (Diag assembly).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.diagAssembly`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.diagAssembly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four literal coordinate diagonal sums and two singleton axes give exactly the scalar ambient identity, checked row by row.

**Theorem 1.37 (Zero proj).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.zeroProj`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.zeroProj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.38 (Proj selected sum).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projSelectedSum`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projSelectedSum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.39 (Selected orthogonal).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.selectedOrthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.selectedOrthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.40 (Sum mul axis zero).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.sumMulAxisZero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.sumMulAxisZero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.41 (Axis mul sum zero).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisMulSumZero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisMulSumZero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.42 (Proj sum with axis).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projSumWithAxis`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projSumWithAxis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An exact finite coordinate, support, projection, or schedule identity used in the literal weighted assembly.

**Theorem 1.43 (Proj trace zero).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projTraceZero`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projTraceZero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual finite idempotent of trace zero vanishes.

**Theorem 1.44 (Diag not proj).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.diagNotProj`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.diagNotProj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal two-row diagonal with one entry strictly between zero and one is not a projection.

**Theorem 1.45 (Normal traces).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.normalTraces`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.normalTraces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both idempotent factors in the nondegenerate normal pair have trace one.

**Theorem 1.46 (High traces).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.highTraces`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.highTraces` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both idempotents in the high weighted pair have trace one by the exact integer trace equation.

**Theorem 1.47 (Lift trace).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.liftTrace`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.liftTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coordinate lift preserves trace of the embedded two-row matrix.

**Theorem 1.48 (Axis trace).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.axisTrace`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.axisTrace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual coordinate-axis projection has trace one.

**Theorem 1.49 (Full assembly).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.fullAssembly`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.fullAssembly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Construct the six global symmetric idempotents with the ternary partition, orthogonality, exact scalar weighted sum, and all six exact traces.

**Theorem 1.50 (Vert card).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.vertCard`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.vertCard` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ambient finite coordinate type has cardinality exactly twice q.

**Theorem 1.51 (Full nine outcomes).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.fullNineOutcomes`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.fullNineOutcomes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All nine actual outcome matrices are PSD symmetric idempotents, satisfy all four partitions and within-question orthogonality, the weighted sum, and exact trace counts.

**Theorem 1.52 (Projection trace rank).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.projectionTraceRank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.projectionTraceRank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An actual finite idempotent matrix has trace equal to its matrix rank.

**Theorem 1.53 (Full nine outcome ranks).**

Lean statement: `D5/S3/QuadraticForms/NineCpsdAssembly.fullNineOutcomeRanks`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/NineCpsdAssembly.fullNineOutcomeRanks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full nine-outcome construction has exact matrix ranks q,q,q,q,q,q,q,q-p,p with all geometric and weighted identities.

## References

- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisDisjoint`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisIdem`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisLiftDisjoint`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisMulSumZero`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOff`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOffDiag`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSumOn`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisSymm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.axisTrace`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetBounds`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetFirst`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetLast`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetLeft`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.budgetTransition`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.diagAssembly`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.diagNotProj`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.embedDisjoint`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.embedGram`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.fullAssembly`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.fullNineOutcomeRanks`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.fullNineOutcomes`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.hi_inj`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.highTraces`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.left_inj`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.left_ne_last`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftAdd`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftAxis`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftAxisDisjoint`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftDisjoint`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftMul`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftSmul`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftSymm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.liftTrace`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.lo_inj`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.lo_ne_hi`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.normalTraces`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projAdd`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projCompl`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projLift`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projSelectedSum`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projSum`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projSumWithAxis`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projTraceZero`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projectionPSD`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.projectionTraceRank`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.right_inj`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.right_ne_first`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.selectedOrthogonal`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.sumIdem`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.sumMulAxisZero`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.sumSymm`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.vertCard`
- Truth anchor: `D5/S3/QuadraticForms/NineCpsdAssembly.zeroProj`
- Dependency: [D5/S3/QuadraticForms/NineCpsdRotation](NineCpsdRotation.md)
- Dependency: [D5/S3/QuadraticForms/NineCpsdWeightedPair](NineCpsdWeightedPair.md)
