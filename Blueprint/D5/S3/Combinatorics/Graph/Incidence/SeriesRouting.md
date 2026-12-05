# Series compression of absolute character routing

## Abstract

Conserved flows identify a lossless record-routing quotient for equal characters with the same eligibility.

**Theorem 1.1 (Consolidate on one eligible record per character class).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.eligible_quotient_dominates`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.eligible_quotient_dominates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rows are convex in the distributed class mass. A record with actual positive allocation dominates the current split. Quotient and lift keep all item masses exact; the result has no cross-record quotas.

**Theorem 1.2 (Subdivide without changing the optimized score).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.subdivide_same_ceilings`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.subdivide_same_ceilings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every new degree-two conservation equation identifies the adjacent edge flows. The original endpoint equations then match exactly, including an original loop. The two router families have the same upper bounds under common eligibility and positive total edge weight; this is an absolute-row statement, not a CFC operator result.

Equal eligibility matters: two unit copies of the same sign eligible at {0,1} and {1,2}, with an independent sign of mass two forced to record 1, score four at the separate records 0 and 2 but only two when merged onto the common record.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.eligible_quotient_dominates`
- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/SeriesRouting.subdivide_same_ceilings`
