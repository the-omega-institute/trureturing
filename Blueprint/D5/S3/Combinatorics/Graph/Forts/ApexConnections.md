# Connecting apices with private leaves

## Abstract

Changing edges among apices with common private leaf pairs preserves the minimal forts.

**Theorem 1.1 (Minimal forts under changes of apex edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.isMinimalFort_iff_of_privateLeaves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexConnections.isMinimalFort_iff_of_privateLeaves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consider two decidable simple graphs on the same finite vertices. Their adjacency agrees whenever one endpoint is outside the chosen apex set. Each apex has two distinct private leaves shared by both graphs. A fort containing an apex contains both of its leaves, which themselves form a fort. Thus each minimal fort avoids the apices. Its fort condition, and the condition for every subset of it, use only unchanged adjacencies.

**Theorem 1.2 (The three fort parameters depend only on minimal forts).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.parameters_eq_of_minimalForts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexConnections.parameters_eq_of_minimalForts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the two graphs have the same inclusion-minimal forts, each fort in either graph contains a fort in the other. Shrinking the members of a packing preserves disjointness and cardinality because forts are nonempty. The same containment also preserves transversals and, by nonnegativity, the feasible fractional covers in both directions.

**Definition 1.3 (Vertices of the connected gadgets).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexConnections.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An index is paired with a vertex in its gadget. The gadget vertices consist of the apex, the old graph and two new leaves.

**Definition 1.4 (Gadgets joined at their apices).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexConnections.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take disjoint copies of the apex gadget and add the edges of a simple connector graph between the apices.

**Theorem 1.5 (Adjacency within and between gadgets).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.adj_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexConnections.adj_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An edge is either internal to one gadget, or it joins two apices whose indices are adjacent in the connector graph.

**Theorem 1.6 (Minimal forts of the disjoint gadgets).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.isMinimalFort_iff_disjointCopies`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexConnections.isMinimalFort_iff_disjointCopies` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each apex still has its two private leaves. Only edges between apices change, so the graph has exactly the minimal forts of the disjoint union of the gadgets.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.adj_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.isMinimalFort_iff_disjointCopies`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.isMinimalFort_iff_of_privateLeaves`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexConnections.parameters_eq_of_minimalForts`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves](ApexTwoLeaves.md)
- Dependency: [D5/S3/Combinatorics/Graph/Forts/DisjointCopies](DisjointCopies.md)
