# Connected exact spider hosts at orders six and eight

## Abstract

Finite attachment certificates rule out the connected counterexamples at orders six and eight.

**Definition 1.1 (Candidate counterexamples).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.claim`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The claim asserts that there is a connected exact host on eight vertices or a connected exact host on six vertices without a set of four vertices whose induced graph can be labeled as a spanning subgraph of the four-vertex path.

**Theorem 1.2 (Exclusion of both counterexamples).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The checked vertex attachments give an empty representative cover at order eight. At order six, each representative has a checked set of four vertices whose induced graph fits within the four-vertex path, and an isomorphism transports the witness to any connected exact host of that order.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedObstructions.result`
- Dependency: [D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay](AttachmentReplay.md)
