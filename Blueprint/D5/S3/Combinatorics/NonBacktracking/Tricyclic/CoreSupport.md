# Endpoint and transition certificates on the listed cores

## Abstract

The listed cores provide checked endpoint, incidence and hub relabeling data. The rational row transition is cast to real entries. Exact checks supply stochasticity and strictly decreasing distance witnesses for positive paths.

**Theorem 1.1 (Endpoint bounds and order).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.ends_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.ends_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Each row has canonically ordered endpoints in its branch range, as needed for the branch coordinates of subdivisions.

**Theorem 1.2 (Core edge count bounds).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.endpoints_size_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.endpoints_size_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every listed core has three through six edges, giving the sizes and nonemptiness needed for subdivision counts, connectivity and the expanded-chain metric.

**Theorem 1.3 (Branch incidence bound).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.branch_min_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.branch_min_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every branch has at least three outgoing darts. The subdivision uses this bound at branch vertices.

**Theorem 1.4 (A dart at every branch).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.branch_tail_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.branch_tail_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Positive incidence gives a dart tail at every branch, used to connect realized vertices and recover all original branch coordinates.

**Theorem 1.5 (Hub rotation transports endpoints).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.hub_rotation_endpoints`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.hub_rotation_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

The cyclic permutation of the three hub arms carries both endpoints of every strand with the indicated orientation flip, as required by the subdivision isomorphism.

**Theorem 1.6 (Reversal properties).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.reverse_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.reverse_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Reversal is involutive, has no fixed dart, preserves the edge, and exchanges the head and tail.

**Theorem 1.7 (Row and column sums).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_stochastic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_stochastic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every real core transition is doubly stochastic.

**Theorem 1.8 (Positive reachability).**

Lean statement: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_reaches`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_reaches` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wei Li; Wensheng Sun; Yujun Yang (2026). *Extremal problems for nonbacktracking Kemeny's constant*. DOI: [10.48550/arXiv.2612.12817](https://doi.org/10.48550/arXiv.2612.12817). URL: <https://arxiv.org/pdf/2612.12817v1#page=22>.

*Commentary.*

Every pair of core darts is connected by a positive-transition path, proved by descent in a checked distance table.

## References

- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.branch_min_degree`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.branch_tail_exists`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.endpoints_size_bounds`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.ends_bounds`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.hub_rotation_endpoints`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.reverse_spec`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_reaches`
- Truth anchor: `D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreSupport.transitionReal_stochastic`
- Dependency: [D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core](Core.md)
