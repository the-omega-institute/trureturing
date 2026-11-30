# Byrne–Sherwood–Wilmarth Conjecture 2

## Abstract

The least used-glove cost on a complete graph with n positive players is n minus one.

**Definition 1.1 (Costs of complete-graph schedules).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Complete.completeCosts`

*Formalization.* `D5/S3/Combinatorics/CleanHandshake/Complete.completeCosts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

A natural number is a possible cost if some glove type has a schedule of that cost on the complete graph and the schedule has a clean trace.

**Theorem 1.2 (Complete-graph lower bound).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Complete.clean_complete_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/Complete.clean_complete_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

Every clean schedule uses at least one fewer glove than there are players. Join the two owners of each used glove, assigning the distinguished vertex to an untouched side. With too few gloves, the component count gives two unmarked players, one for the first-touch marks and one for the last-touch marks. Their prescribed handshake must use two distinct physical gloves because all direct touches of one glove lie in a single component. The union transfers a persistent label from the first component to a side touched later in the second, which contradicts cleanliness.

**Theorem 1.3 (Exact glove number).**

Lean statement: `D5/S3/Combinatorics/CleanHandshake/Complete.complete_glove_number`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/CleanHandshake/Complete.complete_glove_number` (`✓ std3`). ∎

*Resolves.* `Problems/byrne-sherwood-wilmarth-clean-handshake-conjecture-2` (proved) by `D5/S3/Combinatorics/CleanHandshake/Complete.complete_glove_number`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"byrne-sherwood-wilmarth-clean-handshake-conjecture-2","declaration_gid":"D5/S3/Combinatorics/CleanHandshake/Complete.complete_glove_number","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* John Byrne, Colby Sherwood, Brian Wilmarth (2026). *Clean handshake sequences*. DOI: [10.48550/arXiv.2610.17602](https://doi.org/10.48550/arXiv.2610.17602). URL: <https://arxiv.org/abs/2610.17602v2>.

*Commentary.*

For every positive n, the least cost for the complete graph on n players is n minus one. The matching construction gives each player except the last one glove, schedules every pair of those players first, and then schedules their single-glove handshakes with the last player. Each edge is scheduled exactly once. The one-player schedule has no moves and uses zero gloves.

## References

- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Complete.clean_complete_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Complete.completeCosts`
- Truth anchor: `D5/S3/Combinatorics/CleanHandshake/Complete.complete_glove_number`
- Dependency: [D5/S3/Combinatorics/CleanHandshake/ComponentDeficit](ComponentDeficit.md)
- Dependency: [D5/S3/Combinatorics/CleanHandshake/Model](Model.md)
