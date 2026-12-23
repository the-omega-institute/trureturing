# The fifteen tricyclic multigraph cores

## Abstract

With excess degree four, the branch count is one through four and the edge count is the branch count plus two. The classification uses endpoint multisets with incidence and cut tests, and validity and distinctness certify the irredundant list of fifteen rows.

**Theorem 1.1 (Exhaustion of sorted codes).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

All nondecreasing endpoint-code lists, including repeated codes, with the required length and core conditions are covered by a listed row up to vertex relabeling.

**Theorem 1.2 (Classification of endpoint lists).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A list of canonically oriented endpoint pairs in any list order satisfying the conditions has a listed row and a vertex permutation yielding the same edge multiset.

**Theorem 1.3 (Validity of the rows).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.listed_core_conditions`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.listed_core_conditions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every row satisfies the edge count, incidence and cut conditions.

**Theorem 1.4 (Distinctness of the rows).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.listed_cores_distinct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.listed_cores_distinct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

A vertex relabeling preserving the multiset of listed edges forces the two row indices to coincide.

**Theorem 1.5 (Matching edge occurrences).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.endpoint_index_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.endpoint_index_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The counts of equal endpoint values give bijective fibers, which combine to a bijection of indices preserving all occurrences.

**Theorem 1.6 (Classification with indexed edges).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified_edge_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified_edge_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The endpoint classification returns an edge-index bijection as well as the vertex permutation.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified_edge_equiv`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.classified_endpoints`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.endpoint_index_equiv`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.listed_core_conditions`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/Classification.listed_cores_distinct`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core](Core.md)
