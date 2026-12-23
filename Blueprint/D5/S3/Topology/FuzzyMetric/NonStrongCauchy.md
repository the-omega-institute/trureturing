# Strict fuzzy contractivity in a non-strong space

## Abstract

Strict fuzzy contractivity in a non-strong space

Xu, Ji and Qiu ask whether strongness is necessary for strict fuzzy contractivity to imply the Cauchy property in Problem 4 of arXiv:2609.03372v1. Use the three points 0, 1 and 2 with similarity t divided by t plus the squared difference of the two real coordinates.

**Theorem 1.1 (A three-point space for product and Łukasiewicz).**

Lean statement: `D5/S3/Topology/FuzzyMetric/NonStrongCauchy.problem4`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/FuzzyMetric/NonStrongCauchy.problem4` (`✓ std3`). ∎

*Resolves.* `Problems/xu-ji-qiu-2026-fuzzy-metric-problem-4` (proved) by `D5/S3/Topology/FuzzyMetric/NonStrongCauchy.problem4`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"xu-ji-qiu-2026-fuzzy-metric-problem-4","declaration_gid":"D5/S3/Topology/FuzzyMetric/NonStrongCauchy.problem4","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

The three-point similarity is a George–Veeramani fuzzy metric for both product and Łukasiewicz. Both same-time triangle laws fail. For every admissible control and every strictly fuzzy-contractive sequence, all terms from index two equal the term at index two and the sequence is Cauchy.

The two-term weighted Cauchy–Schwarz inequality bounds the combined squared separation divided by the combined time. After taking reciprocals this gives the product triangle for all positive real input times. Łukasiewicz is bounded by product on the unit square. At the triple (0,1,2), the product bound fails at time one with 1/5 < 1/4. The Łukasiewicz bound fails at time three with 3/7 < 1/2.

The adjacent time-one similarities are 1/5, 1/2 or 1. Contractivity strictly increases each value below 1 and keeps 1 fixed. Thus the third adjacent value is 1 and stays 1 thereafter. The diagonal axiom makes the sequence constant on the resulting tail.

## References

- Truth anchor: `D5/S3/Topology/FuzzyMetric/NonStrongCauchy.problem4`
- Dependency: [D5/S3/Topology/FuzzyMetric/Basic](Basic.md)
