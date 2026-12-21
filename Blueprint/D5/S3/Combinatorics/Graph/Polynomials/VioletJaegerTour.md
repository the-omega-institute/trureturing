# Ribbon tours and the first differing decision

## Abstract

Each incidence has a dart at each endpoint. A ribbon rotation is cyclic on each vertex star. At a retained incidence the tour crosses to the opposite dart before rotating. At an omitted incidence it rotates at the current vertex.

**Theorem 1.1 (Forest tour cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sameCycle_iff_reachable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sameCycle_iff_reachable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite incidence set with distinct endpoint pairs, the tour darts are in the same permutation cycle exactly when their tails are connected in the retained forest. Adding a forest edge exchanges the successors of its opposite darts and joins their two cycles.

**Theorem 1.2 (The spanning-tree tour).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.tour_isCycleOn_univ_of_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.tour_isCycleOn_univ_of_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the retained graph is a spanning tree, all darts of the ambient incidence graph belong to one tour cycle.

**Theorem 1.3 (The first different successor is at a violet dart).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.violet_first_divergence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.violet_first_divergence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two distinct retained sets with violet Jaeger tours from the same base agree through the first dart where one keeps the incidence and the other skips it, provided the first tour visits every dart. This dart is violet because an earlier reading at the opposite end would already have distinguished the tours.

**Theorem 1.4 (The common first-label prefix).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.firstLabelOrder_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.firstLabelOrder_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The label at either dart of an incidence is its emerald endpoint. When both tours encounter every label, agreement through a given dart gives the same first-occurrence times up to that dart. The label at the dart itself belongs to the common initial segment.

**Theorem 1.5 (The common remaining incidence graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.remaining_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.remaining_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Agreement on the darts and decisions strictly before a given time makes the same deletions in both runs. Every retained incidence survives the deletions of its own run.

**Theorem 1.6 (The first differing decision crosses the erased tree cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.first_divergence_cut_sides`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.first_divergence_cut_sides` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Erase the first differing incidence from the retaining forest. Every dart up to and including the divergent violet dart lies in the component of its violet endpoint. The two endpoints are disconnected after erasure, and the next dart is read at the emerald endpoint.

**Theorem 1.7 (The tour segment in the entered component).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.visit_cut_segment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.visit_cut_segment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After crossing a retained incidence of a finite ribbon forest with distinct endpoint pairs, the tour reaches every dart on the entered side of the erased incidence along a segment wholly within that side. The conclusion applies to a crossing from either color.

**Theorem 1.8 (Earlier deletion of the other crossings into the emerald side).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.crossing_deleted_before_violet_visit`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.crossing_deleted_before_violet_visit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a retained violet dart, every other incidence with its emerald endpoint inside the entered component and its violet endpoint outside was omitted and already read in a violet Jaeger tour. Hence it is absent from the remaining incidence set, including at a first divergence.

**Theorem 1.9 (A violet Jaeger representative for each emerald degree vector).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.exists_violetJaeger_of_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.exists_violetJaeger_of_isTree` (`✓ std3`). ∎

*Citation.* Tamás Kálmán, Lilla Tóthmérész (2020). *Hypergraph polynomials and the Bernardi process*. DOI: [10.5802/alco.129](https://doi.org/10.5802/alco.129). URL: <https://alco.centre-mersenne.org/articles/10.5802/alco.129/>.

*Commentary.*

For any base dart in a finite ribbon incidence graph with distinct endpoint pairs, every spanning tree's full emerald degree vector is realized by a violet Jaeger spanning tree. Minimize the lexicographic tour decisions on the finite family of spanning trees with those degrees, preferring omission at violet darts and retention at emerald darts. If an omitted incidence is first read at emerald, exchanging it with the first tree edge of the path from that emerald vertex preserves the degrees. The cut-segment property shows that the first changed decision improves the word.

**Theorem 1.10 (Emerald degrees count the retained incidences).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The retained incidences partition into fibers of the emerald endpoint map. Summing the fiber cardinalities over all emerald labels counts each retained incidence once.

**Theorem 1.11 (The emerald degree sum of a spanning tree).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree_of_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree_of_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With distinct endpoint pairs, the retained incidences correspond bijectively to edges of the retained simple graph. In a spanning tree, the sum of the emerald degrees is therefore the total number of vertices of both colors minus one.

**Theorem 1.12 (The constant total of the integer hypertree coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree_sub_one_of_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree_sub_one_of_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtracting one from each emerald degree in the integers removes the number of emerald labels from the degree sum. Every spanning tree thus gives the same coordinate total, the number of violet vertices minus one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.crossing_deleted_before_violet_visit`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.exists_violetJaeger_of_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.firstLabelOrder_prefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.first_divergence_cut_sides`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.remaining_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sameCycle_iff_reachable`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree_of_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.sum_emeraldDegree_sub_one_of_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.tour_isCycleOn_univ_of_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.violet_first_divergence`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour.visit_cut_segment`
