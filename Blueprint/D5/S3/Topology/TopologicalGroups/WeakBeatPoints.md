# Weak beat points of Alexandroff paratopological groups

## Abstract

Weak beat points exist exactly in nondiscrete T₀ Alexandroff paratopological groups.

**Definition 1.1 (Down weak beat point).**

Lean statement: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.DownWeakBeatPoint`

*Formalization.* `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.DownWeakBeatPoint` (`✓ std3`).

*Citation.* Tayomara Borsich; Pedro J. Chocano (2026). *On the existence and properties of Alexandroff paratopological groups*. DOI: [10.48550/arXiv.2604.26730](https://doi.org/10.48550/arXiv.2604.26730). URL: <https://arxiv.org/html/2604.26730v3#S4.SS1.p9.1>.

*Commentary.*

The minimal open neighborhood of a point, with that point removed, is contractible in its subspace topology.

**Definition 1.2 (Up weak beat point).**

Lean statement: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.UpWeakBeatPoint`

*Formalization.* `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.UpWeakBeatPoint` (`✓ std3`).

*Citation.* Tayomara Borsich; Pedro J. Chocano (2026). *On the existence and properties of Alexandroff paratopological groups*. DOI: [10.48550/arXiv.2604.26730](https://doi.org/10.48550/arXiv.2604.26730). URL: <https://arxiv.org/html/2604.26730v3#S4.SS1.p9.1>.

*Commentary.*

The minimal closed neighborhood of a point, with that point removed, is contractible in its subspace topology.

**Definition 1.3 (Weak beat point).**

Lean statement: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.WeakBeatPoint`

*Formalization.* `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.WeakBeatPoint` (`✓ std3`).

*Citation.* Tayomara Borsich; Pedro J. Chocano (2026). *On the existence and properties of Alexandroff paratopological groups*. DOI: [10.48550/arXiv.2604.26730](https://doi.org/10.48550/arXiv.2604.26730). URL: <https://arxiv.org/html/2604.26730v3#S4.SS1.p9.1>.

*Commentary.*

A point is a down weak beat point or an up weak beat point.

**Theorem 1.4 (Discreteness classifies weak beat points).**

Lean statement: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.weakBeatPoint_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.weakBeatPoint_classification` (`✓ std3`). ∎

*Resolves.* `Problems/borsich-chocano-2026-weak-beat-points` (proved) by `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.weakBeatPoint_classification`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"borsich-chocano-2026-weak-beat-points","declaration_gid":"D5/S3/Topology/TopologicalGroups/WeakBeatPoints.weakBeatPoint_classification","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tayomara Borsich; Pedro J. Chocano (2026). *On the existence and properties of Alexandroff paratopological groups*. DOI: [10.48550/arXiv.2604.26730](https://doi.org/10.48550/arXiv.2604.26730). URL: <https://arxiv.org/html/2604.26730v3#S4.SS1.p9.1>.

*Commentary.*

A T₀ Alexandroff group with continuous multiplication has a weak beat point if and only if its topology is nondiscrete. In that case every point has two contractible punctured minimal neighborhoods. This answers the noncompact question in Section 4.1 under the T₀ convention of Section 2 and also applies to compact groups.

With the order oriented so that the minimal open neighborhoods are principal lower sets, fixed translations preserve the order on both sides. Nondiscreteness yields a strict comparison and hence an element a greater than the identity. On the strict positive cone, right multiplication by a is pointwise above both the identity map and the constant a. On the strict negative cone, right multiplication by the inverse of a is pointwise below both the identity map and that constant inverse.

For continuous maps related pointwise by specialization, use the first map before time one and the second at time one in the real unit interval. The second preimage of each open set lies in the first, so the preimage under the homotopy is open. Concatenating the resulting homotopies contracts the cones. Left translation gives the corresponding contractions at each point. In the discrete case the punctured neighborhoods are empty, which excludes contractibility.

## References

- Truth anchor: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.DownWeakBeatPoint`
- Truth anchor: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.UpWeakBeatPoint`
- Truth anchor: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.WeakBeatPoint`
- Truth anchor: `D5/S3/Topology/TopologicalGroups/WeakBeatPoints.weakBeatPoint_classification`
