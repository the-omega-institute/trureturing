# Padding and polynomial scales

## Abstract

Exponential upward ratios can be placed at polynomial scales that defeat any fixed degree bound.

For each degree bound d, choose lengths comparable to the (d + 7)-th root of the upward ratio. The Appendix inequalities give both a polynomial upper bound on the downward ratio and an eventual lower bound against every polynomial of degree at most d.

**Definition 1.1 (Comparison hypotheses).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.AppendixBounds`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/PaddingScale.AppendixBounds` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The structure carries nonnegativity of the upward and downward quantities and both inequalities relating them to the mixed quantity.

**Definition 1.2 (Padding data).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.HalfGraphPadding`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/PaddingScale.HalfGraphPadding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A two-parameter padding operation has length twice the source size plus the padding count, preserves the upward ratio, and satisfies the comparison bounds. The source ratios have an exponential lower bound.

**Definition 1.3 (Polynomially bounded families).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.PStable`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/PaddingScale.PStable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A real polynomial bounds the downward function at the length of each member of the family.

**Definition 1.4 (One bound with finite exceptions).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.UniversalBound`

*Formalization.* `D5/S3/Combinatorics/Graph/PStability/PaddingScale.UniversalBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A single real polynomial is required to have a finite violating set in every polynomially bounded family.

**Theorem 1.5 (One family for each degree bound).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.stable_family_above_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/PaddingScale.stable_family_above_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the supplied padding data and every natural degree bound, there is a polynomially bounded family with unbounded lengths. Each polynomial of at most that degree is exceeded by every sufficiently long member, with a threshold allowed to depend on the polynomial.

**Theorem 1.6 (Failure of the universal bound).**

Lean statement: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.no_universal_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PStability/PaddingScale.no_universal_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the family selected by the proposed polynomial's degree. Its unbounded lengths force infinitely many exceptions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.AppendixBounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.HalfGraphPadding`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.PStable`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.UniversalBound`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.no_universal_polynomial`
- Truth anchor: `D5/S3/Combinatorics/Graph/PStability/PaddingScale.stable_family_above_degree`
