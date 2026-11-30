# Colex shelling of cographic faces

## Abstract

Order the spanning independent column sets by colexicographic order. Each independent set lies in the interval belonging to the first basis that contains it.

**Theorem 1.1 (Restriction face).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.restriction_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.restriction_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

The restriction face of a basis consists of elements whose removal leaves a face in an earlier basis. It is a subset of that basis.

**Theorem 1.2 (First containing basis).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.first_basis_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.first_basis_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

For a fixed column basis B, a subset S of B is contained in no earlier basis exactly when it contains the restriction face of B.

**Theorem 1.3 (Column bases as facets).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.mem_columnFacets`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.mem_columnFacets` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

Membership in the finite set of column facets is equivalent to being an independent spanning set.

**Theorem 1.4 (Counting normalized coefficients).**

Lean statement: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.reliabilityH_coeff_eq_card_restrictions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.reliabilityH_coeff_eq_card_restrictions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tingzeng Wu; Xueqing Li; Jianxuan Luo; Hong-Jian Lai (2026). *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths*. URL: <https://arxiv.org/html/2611.12302v1#S4.p1.1>.

*Commentary.*

For a binary basis of simple cycles in a connected finite multigraph, the coefficient of degree n is the number of column bases whose restriction face has size n. Summation over each Boolean face interval leaves the monomial of its restriction face.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.first_basis_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.mem_columnFacets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.reliabilityH_coeff_eq_card_restrictions`
- Truth anchor: `D5/S3/Combinatorics/Graph/Reliability/ColumnShelling.restriction_subset`
- Dependency: [D5/S3/Combinatorics/Graph/Reliability/Cographic](Cographic.md)
