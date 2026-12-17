# Covered facets force a simplex boundary at equality

## Abstract

Minimum support of a finite simplicial cycle

**Theorem 1.1 (Support cardinality).**

Lean statement: `D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport.card_ge_rank_add_one`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport.card_ge_rank_add_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every one-vertex deletion from a member must occur in another member. Choosing such a member for each deletion gives distinct neighbors of the base.

**Theorem 1.2 (The equality case).**

Lean statement: `D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport.eq_powersetCard_of_card_eq_rank_add_one`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport.eq_powersetCard_of_card_eq_rank_add_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At equality the base and its neighbors exhaust the support. Covering facets of the neighbors forces their outside vertices to agree. This is the tetrahedral link argument used in the weight-33 nine-cube reduction recorded in Requests #1924.

## References

- Truth anchor: `D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport.card_ge_rank_add_one`
- Truth anchor: `D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport.eq_powersetCard_of_card_eq_rank_add_one`
