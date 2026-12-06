# Terminal checks

## Abstract

Spanning, cut, and assignment checks certify connectivity, nonisomorphism, and absence of a local edge-moving involution.

**Theorem 1.1 (Adjacent iff).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.adjacent_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.adjacent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The Boolean adjacency predicate agrees with adjacency in the graph represented by the labels.

**Theorem 1.2 (Reach from sound).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.reachFrom_sound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.reachFrom_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Each vertex reached by the finite expansion from an initial list has a graph walk from the specified root if the initial list does.

**Theorem 1.3 (Connected of spanning).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.connected_of_spanning`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.connected_of_spanning` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A checked spanning expansion proves connectivity of the represented graph.

**Theorem 1.4 (Disconnected of edge cut).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.disconnected_of_edge_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.disconnected_of_edge_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A checked edge cut separating two vertices proves that the graph is disconnected.

**Theorem 1.5 (Assignment of injective).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.assignment_of_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.assignment_of_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An injective assignment satisfying the allowed pair conditions is accepted by the finite partial-assignment search.

**Theorem 1.6 (Iso search of iso).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.isoSearch_of_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.isoSearch_of_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Every actual graph isomorphism yields a successful assignment in the isomorphism search.

**Theorem 1.7 (Witness search of has edge free).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.witnessSearch_of_hasEdgeFree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.witnessSearch_of_hasEdgeFree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Every edge-moving involution yields a successful assignment in the local-witness search.

**Theorem 1.8 (Local fast false of search).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.localFast_false_of_search`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.localFast_false_of_search` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Failure of the complete local-witness search implies failure of the equivalent local-witness test.

**Theorem 1.9 (Usable of connected).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.usable_of_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.usable_of_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Connectivity, the checked edge bound and a positive local-witness check imply usability under the stated nontrivial carrier assumption.

**Theorem 1.10 (Unusable of disconnected).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.unusable_of_disconnected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.unusable_of_disconnected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A disconnected representative fails the usability test.

**Definition 1.11 (Terminal eligibility).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.TerminalEligible`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.TerminalEligible` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

An intrinsic graph predicate requiring connectivity, full support, the edge budget and either room for a paired copy or a local edge-moving involution.

**Definition 1.12 (Represented graph).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.Represented`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.Represented` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A graph is represented if it is isomorphic to a member of the labelled list.

**Definition 1.13 (Terminal coverage).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.TerminalCovers`

*Formalization.* `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.TerminalCovers` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

For every graph, the selected list represents exactly the eligible isomorphism classes represented by the input list.

**Theorem 1.14 (Eligibility across isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalEligible_of_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalEligible_of_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

A graph isomorphism transports connectivity, support, edge count and the local witness.

**Theorem 1.15 (Usability equivalence).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.usableFast_iff_eligible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.usableFast_iff_eligible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

The checked boolean criterion is equivalent to intrinsic terminal eligibility of the labelled graph.

**Theorem 1.16 (Coverage by filtering).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalCovers_filter`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalCovers_filter` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Filtering a list by the checked criterion preserves precisely its eligible represented isomorphism classes.

**Theorem 1.17 (Representation in append).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.represented_append`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.represented_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Representation by concatenation is equivalent to representation by one of its two lists.

**Theorem 1.18 (Coverage under append).**

Lean statement: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalCovers_append`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalCovers_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Stephan Dominique Andres; Igor Režan (2026). *Counting graphs admitting a strictly matched involution*. DOI: [10.48550/arXiv.2611.06703](https://doi.org/10.48550/arXiv.2611.06703). URL: <https://arxiv.org/abs/2611.06703v1>.

*Commentary.*

Coverage of eligible isomorphism classes composes across concatenated input and selected lists.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.Represented`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.TerminalCovers`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.TerminalEligible`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.adjacent_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.assignment_of_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.connected_of_spanning`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.disconnected_of_edge_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.isoSearch_of_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.localFast_false_of_search`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.reachFrom_sound`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.represented_append`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalCovers_append`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalCovers_filter`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.terminalEligible_of_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.unusable_of_disconnected`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.usableFast_iff_eligible`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.usable_of_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/MatchedInvolution/TerminalChecks.witnessSearch_of_hasEdgeFree`
- Dependency: [D5/S3/Combinatorics/Graph/MatchedInvolution/CutCertificates](CutCertificates.md)
