# Rooted attachments

## Abstract

Attaching rooted gadgets preserves core and fiber distances

**Definition 1.1 (Attachment vertices).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Vertices are core vertices or pairs of a gadget index and a nonroot vertex of that gadget.

**Definition 1.2 (Gadget fibers).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

fiber embeds a gadget and identifies its root with the selected core vertex.

**Theorem 1.3 (Identification at the root).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber_root`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root maps to the core vertex selected by the site embedding.

**Theorem 1.4 (Injectivity of the fiber map).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Within each gadget, the fiber map is injective.

**Definition 1.5 (Core retraction).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.coreRetract`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.coreRetract` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

coreRetract sends an attachment vertex to its core vertex.

**Theorem 1.6 (Collapse of a fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.coreRetract_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.coreRetract_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The core retraction sends the entire fiber to its selected core vertex.

**Theorem 1.7 (Characterization of the fiber range).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.mem_range_fiber_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.mem_range_fiber_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An ambient vertex lies in a fiber exactly when its core retraction is that fiber’s site. Injectivity of the site map distinguishes the fibers.

**Definition 1.8 (Fiber retraction).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

fiberRetract retains a vertex in a selected gadget and maps exterior vertices to the selected root.

**Theorem 1.9 (Retraction on a fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Retracting a vertex embedded in its own fiber recovers the original gadget vertex.

**Theorem 1.10 (Retraction on the core).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract_core`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every core vertex retracts to the selected gadget’s root.

**Definition 1.11 (Attachment graph).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The attachment graph contains core edges and the edges of each rooted gadget.

**Theorem 1.12 (Attachment adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.adj_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.adj_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adjacency in the attachment graph is exactly core adjacency or adjacency inside one common gadget fiber.

**Theorem 1.13 (Core distance preservation).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.edist_core`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.edist_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Core walks embed in the attachment graph. Retracting ambient walks collapses gadget steps to repetitions and gives the reverse inequality for extended distance.

**Theorem 1.14 (Fiber distance preservation).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.edist_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.edist_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Gadget walks embed in the attachment graph. Retraction onto a single fiber sends exterior vertices to its root and removes collapsed steps, giving the reverse distance bound.

**Theorem 1.15 (Shortening outside a fiber).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.lt_edist_outside`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.lt_edist_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a tip has finite extended distance d from its gadget root, every exterior vertex has ambient extended distance strictly greater than d from the tip. Any walk to the exterior has a shorter prefix ending at the root.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.adj_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.coreRetract`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.coreRetract_fiber`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.edist_core`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.edist_fiber`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract_core`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiberRetract_fiber`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.fiber_root`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.lt_edist_outside`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment.mem_range_fiber_iff`
