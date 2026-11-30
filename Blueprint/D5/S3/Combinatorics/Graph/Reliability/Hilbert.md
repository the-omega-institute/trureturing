# Cographic Hilbert function

## Abstract

Colex intervals count normalized reliability coefficients. Triangular polynomial restriction yields independent classes in the quotient by the cut and cycle relations.

**Theorem 1.1 (From graph reliability to graded dimension).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/Hilbert.reliabilityH_coeff_le_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/Hilbert.reliabilityH_coeff_le_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

For a connected finite multigraph and a binary basis of simple cycles, the coefficient of every degree of the normalized reliability polynomial is at most the dimension of that degree of the cographic algebra over the field with two elements. Order the independent spanning sets of cographic columns in descending colex order. Every independent set lies in the Boolean interval from the restriction face of its first containing basis up to that basis. Summing the deletion weights in that interval leaves a single monomial of the restriction-face degree. The restriction-face monomials give independent classes by taking the constant coefficients in the ordered facet expansions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/Hilbert.reliabilityH_coeff_le_finrank`
- Dependency: [D5/S3/Combinatorics/Graph/Reliability/Cographic](Cographic.md)
