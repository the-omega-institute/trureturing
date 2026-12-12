# Vertex attachments in connected exact spider hosts

## Abstract

Checked vertex attachments extend representative covers for connected exact spider hosts.

**Definition 1.1 (Four-vertex path check).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.checkPath`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.checkPath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The check accepts when the list gives four distinct vertices of the six-vertex graph encoded by the mask and every edge among them joins consecutive vertices in the listed order.

**Definition 1.2 (Vertex attachment check).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.checkAttachment`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.checkAttachment` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a parent graph on n minus one vertices, the check requires one row for each nonempty set of neighbours of the new vertex in increasing mask order. Each decoded row must have the prescribed format and verify either an isomorphism to a listed target or a labeling of six induced vertices whose edge set is strictly comparable with the spider's edge set.

**Definition 1.3 (The six-vertex spider).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.spiderGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.spiderGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On vertices 0 through 5, the edges are 01, 12, 03, 34 and 05, forming legs of lengths 2, 2 and 1.

**Definition 1.4 (Exactness for the spider).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.Exact`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.Exact` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every injective labeling of six host vertices, the induced edge set avoids strict inclusion with the labeled spider's edge set in either direction.

**Definition 1.5 (Cover by graph representatives).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.RepCover`

*Formalization.* `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.RepCover` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every connected exact host on n vertices is isomorphic to a graph encoded by a mask in the list.

**Theorem 1.6 (Cover at order one).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.rep_cover_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.rep_cover_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The list containing only the zero edge mask covers all connected exact hosts on one vertex.

**Theorem 1.7 (Extending a representative cover).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.rep_cover_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.rep_cover_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive n, suppose a list of valid n-vertex masks covers the connected exact hosts of order n. If each parent in the list has a corresponding block that passes the attachment check against the next list, then the next list covers the connected exact hosts of order n plus one.

**Theorem 1.8 (Four-vertex path witnesses from a cover).**

Lean statement: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.exists_comap_le_pathGraph_of_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.exists_comap_le_pathGraph_of_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a representative cover at order six and an equally long list of witnesses, if each paired mask and witness passes the path check, every connected exact host on six vertices has four vertices that can be labeled so their induced graph is a spanning subgraph of the four-vertex path.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.Exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.RepCover`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.checkAttachment`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.checkPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.exists_comap_le_pathGraph_of_cover`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.rep_cover_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.rep_cover_step`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay.spiderGraph`
- Dependency: [D5/S3/Combinatorics/Graph/SpiderExactness/ConnectedInduced](ConnectedInduced.md)
