# Graphic exchange for violet Jaeger trees

## Abstract

Spanning trees give a graphic matroid on the actual edges of a finite connected graph. A forced incidence in a remaining incidence graph yields reciprocal transfers of emerald degrees.

**Theorem 1.1 (Exchange of spanning tree edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.spanningTree_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.spanningTree_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Removing a tree edge disconnects its endpoints in the resulting forest. A walk in the other spanning tree crosses between forest components. Adding that crossing edge preserves acyclicity and restores the original edge count. Extending the forest to a spanning tree then gives equality by the edge count.

**Theorem 1.2 (Graphic bases are spanning trees).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.graphicMatroid_isBase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.graphicMatroid_isBase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A set of unordered vertex pairs is a basis exactly when it is an ambient edge subset and its graph on the full vertex type is a tree.

**Theorem 1.3 (The forest induces a tree on either side of a deleted edge).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.induce_delete_edge_component_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.induce_delete_edge_component_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every forest edge is a bridge. After deleting the edge, the component of one endpoint excludes the other endpoint. The induced graph in the original forest is connected because it contains the connected component graph after deletion. It inherits acyclicity from the forest.

**Theorem 1.4 (Partition counts are emerald degrees).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.groupedCount_eq_emeraldDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.groupedCount_eq_emeraldDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each actual incidence has a unique emerald endpoint. The edges with a given emerald label are precisely the incidence set of that vertex in the selected graph.

**Theorem 1.5 (The emerald degree sum forces an incidence across a cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.forced_incidence_of_emerald_cut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.forced_incidence_of_emerald_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the retaining edge set induces a tree on a vertex set U. A retained incidence with its emerald end inside U and its violet end outside U is the only such incidence in the remaining graph. The sum of emerald degrees over U counts each internal tree edge once and includes the outgoing incidence, giving the number of vertices of U. An acyclic realization that skips the incidence has at most one fewer internal edge than vertices in U. Equality of the emerald degrees therefore forces the incidence.

**Theorem 1.6 (Reciprocal exchange at a forced incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.reciprocal_transfer_of_forced_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.reciprocal_transfer_of_forced_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose one spanning tree skips an incidence and every spanning tree with the retaining tree’s emerald degrees uses that incidence. Splitting off the incidence as a singleton gives reciprocal degree transfers with a distinct emerald vertex. The resulting spanning trees reverse the incidence decisions.

At the first differing tour step, the emerald cut supplies the forced incidence once both representatives survive in the common remaining incidence graph and the tour order rules out the other outgoing emerald incidences. [Bernardi process and violet Jaeger trees](https://alco.centre-mersenne.org/item/10.5802/alco.129.pdf)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.forced_incidence_of_emerald_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.graphicMatroid_isBase`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.groupedCount_eq_emeraldDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.induce_delete_edge_component_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.reciprocal_transfer_of_forced_incidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities.spanningTree_exchange`
- Dependency: [D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange](../../Matroids/Polymatroids/PartitionCountExchange.md)
