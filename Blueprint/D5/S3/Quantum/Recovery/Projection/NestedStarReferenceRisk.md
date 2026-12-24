# Exact closed scalar arbitrary-reference nested star risk

## Abstract

Exact closed scalar arbitrary-reference nested star risk

**Theorem 1.1 (Unconstrained branch product increases with risk).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_monotone`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_monotone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the two positive affine factors is strictly increasing over the stated admissible risk range.

**Theorem 1.2 (Canonical branch objective increases with risk).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.baseObjective_monotone`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.baseObjective_monotone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The label-retaining scalar objective is strictly increasing where the endpoint factors are nonnegative.

**Theorem 1.3 (Branch-difference coefficients are affine).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.cWeight_dWeight_affine`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.cWeight_dWeight_affine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference of the two routing widths is the explicit affine function of the error parameter.

**Theorem 1.4 (Strictly opposite endpoint signs force an interior affine zero).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.affine_zero_between`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.affine_zero_between` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The crossover point exists strictly between the supplied endpoints and annihilates the affine function.

**Theorem 1.5 (Exact branch-switch equality).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.switch_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.switch_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At equality of the routing widths, the unconstrained product is exactly the square of the canonical scalar objective.

**Theorem 1.6 (Below-threshold finite optimum certificate).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.below_threshold_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.below_threshold_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the explicit positive-factor candidate and its lower infeasibility certificate, the branch-switch argument proves the candidate feasible and every smaller admissible error infeasible.

**Theorem 1.7 (Radical pivot is the larger product root).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radicalPivot_data`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radicalPivot_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit radical exceeds both factor zeros and solves the positive product equation exactly.

**Theorem 1.8 (Risk product has two affine factors).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_factor`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The general scalar risk product equals the product of the two indicated affine factors.

**Theorem 1.9 (Explicit radical risk has positive factors and unit product).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radicalRisk_data`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radicalRisk_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The closed quadratic root is in the positive-factor branch and gives exact product one.

**Theorem 1.10 (Strict monotonicity on the positive-factor branch).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_positive_factor_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_positive_factor_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both factors increase strictly, so the product is strictly increasing while the initial factors are positive.

**Theorem 1.11 (Admissible floor yields positive product factors).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_floor_factors`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_floor_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At or above the independent counting and uniform-state floor below one, both affine factors are strictly positive.

**Theorem 1.12 (Closed radical-or-floor optimum).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radical_branch_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radical_branch_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the canonical point lies strictly in the Cauchy branch and its product exceeds one, the maximum of the counting floor and radical is the exact smallest feasible scalar error.

**Theorem 1.13 (Canonical risk and reference threshold identities).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.canonical_scalar_data`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.canonical_scalar_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical point has scalar objective exactly one, and comparison of the route widths is equivalent to comparing the reference size with K minus R plus one.

**Theorem 1.14 (Exact product excess above the canonical objective square).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_minus_base_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_minus_base_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The excess is the risk times the squared difference of the square roots of the two widths.

**Theorem 1.15 (Closed optimum below the reference threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.reference_radical_branch`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.reference_radical_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The maximum of the independent floor and explicit radical is exactly feasible, is strictly below canonical risk, and no smaller admissible scalar error works.

**Theorem 1.16 (Canonical optimum at or above the reference threshold).**

Lean statement: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.reference_canonical_branch`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.reference_canonical_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical risk is feasible and every smaller admissible scalar error fails the exact route criterion. The arbitrary joint CPTP reduction, group realization, and pure-state resolvent extraction are separate written mathematics.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.affine_zero_between`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.baseObjective_monotone`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.below_threshold_optimum`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.cWeight_dWeight_affine`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.canonical_scalar_data`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radicalPivot_data`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radicalRisk_data`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.radical_branch_optimum`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.reference_canonical_branch`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.reference_radical_branch`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_factor`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_floor_factors`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_minus_base_sq`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_monotone`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.rootProduct_positive_factor_strict`
- Truth anchor: `D5/S3/Quantum/Recovery/Projection/NestedStarReferenceRisk.switch_identity`
- Dependency: [D5/S3/Quantum/Recovery/Projection/NestedStarReferenceOptimum](NestedStarReferenceOptimum.md)
- Dependency: [D5/S3/Quantum/Recovery/Projection/NestedStarTwirlScalar](NestedStarTwirlScalar.md)
