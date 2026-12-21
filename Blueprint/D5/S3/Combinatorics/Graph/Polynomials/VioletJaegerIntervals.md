# Incidence selections and hypertree intervals

## Abstract

A ribbon incidence has a violet and an emerald endpoint. Swapping the colors in the vertex sum puts the ribbon graph in the vertex order used by the concrete incidence graph. Distinct endpoint pairs let us recover each selected incidence from its unordered edge.

**Theorem 1.1 (Transport of spanning trees).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.spanningTree_map_incidenceEdge_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.spanningTree_map_incidenceEdge_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Mapping the selected incidences to unordered edges preserves and reflects containment and the spanning-tree condition.

**Theorem 1.2 (The emerald coordinate).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.hypertreeVector_map_incidenceEdge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.hypertreeVector_map_incidenceEdge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The emerald coordinate counts the chosen incidences at that label and subtracts one.

**Theorem 1.3 (The fixed-order interval partition).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.hypertrees_fixed_order_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.hypertrees_fixed_order_partition` (`✓ std3`). ∎

*Citation.* Olivier Bernardi, Tamás Kálmán, Alexander Postnikov (2020). *Universal Tutte polynomial*. DOI: [10.48550/arXiv.2004.00683](https://doi.org/10.48550/arXiv.2004.00683). URL: <https://arxiv.org/abs/2004.00683v2>.

*Commentary.*

For a finite connected incidence graph, every integer vector belongs to the activity interval of exactly one hypertree when all hypertrees use the same label order.

**Theorem 1.4 (The shared ordered tour prefix).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.firstLabelOrder_ordered_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.firstLabelOrder_ordered_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When two tours encounter every label and agree through a given time, the lists of labels sorted by first occurrence share a prefix containing the label at that time. The orders give each prefix label the same predecessors.

**Theorem 1.5 (Disjoint intervals at a forced incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.ribbon_intervals_disjoint_of_forced_incidence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.ribbon_intervals_disjoint_of_forced_incidence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two spanning trees of the same ambient incidence set. From the same base dart their visits agree through a shared dart, and their retain/omit decisions agree strictly before it and differ at it. If every spanning tree of the common remaining graph with the retaining tree's emerald degrees contains that incidence, the two tour intervals are disjoint.

**Theorem 1.6 (The unique violet representative).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.existsUnique_violetTree_of_mem_hypertrees`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.existsUnique_violetTree_of_mem_hypertrees` (`✓ std3`). ∎

*Citation.* Tamás Kálmán, Lilla Tóthmérész (2020). *Hypergraph polynomials and the Bernardi process*. DOI: [10.5802/alco.129](https://doi.org/10.5802/alco.129). URL: <https://alco.centre-mersenne.org/articles/10.5802/alco.129/>.

*Commentary.*

The degree vector of any spanning tree of the full ribbon incidence graph has a violet Jaeger representative at the given base dart. At a first divergence, the tree that skips the incidence cannot have the same emerald degrees as the retaining tree because that incidence is forced for the retaining degree in the common remaining graph.

**Theorem 1.7 (The violet tour interval partition).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetIntervals_partition`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetIntervals_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The violet Jaeger intervals of a finite connected ribbon incidence graph partition the integer lattice at any base dart. The first differing incidence gives both disjointness and the shared-prefix transfers that yield coverage among nearest hypertrees.

**Definition 1.8 (Transfer activity flags).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.orderedActivities`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.orderedActivities` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A label is internally active if no earlier label can receive a unit from it and externally active if no earlier label can send a unit to it. Each candidate transfer is tested for membership in the same hypertree family.

**Definition 1.9 (The finite ribbon hypertree family).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.ribbonHypertrees`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.ribbonHypertrees` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite center family consists of all integer degree-minus-one vectors of spanning trees in the full ribbon incidence graph.

**Definition 1.10 (Violet first-incidence activities).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivities`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivities` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each hypertree uses the first occurrence order of emerald endpoints in its unique violet Jaeger representative from the chosen base dart.

**Theorem 1.11 (Violet and fixed-order polynomial equality).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivityPolynomial_eq_fixedOrder`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivityPolynomial_eq_fixedOrder` (`✓ std3`). ∎

*Resolves.* `Problems/tothmeresz-2026-violet-jaeger-tutte` (proved) by `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivityPolynomial_eq_fixedOrder`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"tothmeresz-2026-violet-jaeger-tutte","declaration_gid":"D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivityPolynomial_eq_fixedOrder","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

For every finite connected ribbon incidence graph with distinct endpoint pairs, every base dart and every fixed emerald order, the violet first-incidence activity polynomial equals the fixed-order hypertree Tutte polynomial over the integers. The variables count internal and external activity, with the factor X + Y − 1 when both occur at one label.

Both order assignments partition the integer lattice into intervals whose centers minimize Manhattan distance. The centers have equal coordinate total, the number of violet vertices minus one. The nearest-interval polynomial theorem therefore identifies the two polynomials.

The violet order reads the emerald endpoint of the current incidence at either dart. [Tóthmérész, arXiv v2, Conjecture 5.2](https://arxiv.org/html/2310.20639v2#S5.Thmthm2)

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.existsUnique_violetTree_of_mem_hypertrees`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.firstLabelOrder_ordered_prefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.hypertreeVector_map_incidenceEdge`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.hypertrees_fixed_order_partition`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.orderedActivities`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.ribbonHypertrees`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.ribbon_intervals_disjoint_of_forced_incidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.spanningTree_map_incidenceEdge_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivities`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetActivityPolynomial_eq_fixedOrder`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerIntervals.violetIntervals_partition`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals](ExchangeActivityIntervals.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/TothmereszActivitySeries](TothmereszActivitySeries.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerActivities](VioletJaegerActivities.md)
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/VioletJaegerTour](VioletJaegerTour.md)
