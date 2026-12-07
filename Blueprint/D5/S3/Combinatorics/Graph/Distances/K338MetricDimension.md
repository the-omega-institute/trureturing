# Metric dimension of the direct product K₃ × K₃ × K₈

## Abstract

The direct product of complete graphs of orders 3, 3 and 8 has metric dimension 16.

**Definition 1.1 (Direct product adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.graph` (`✓ std3`).

*Citation.* Briana Foster-Greenwood and Christine Uhl (2025). *The Metric Dimension of the Direct Product of Three Complete Graphs: The Middle Cone Family*. DOI: [10.48550/arXiv.2507.16169](https://doi.org/10.48550/arXiv.2507.16169). URL: <https://arxiv.org/html/2507.16169v1#S5.Thmtheorem2>.

*Commentary.*

A vertex has two coordinates in a three-element set and a third in an n-element set. Two vertices are adjacent exactly when they differ in all three coordinates.

**Definition 1.2 (Metric dimension).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metricDimension`

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metricDimension` (`✓ std3`).

*Citation.* Briana Foster-Greenwood and Christine Uhl (2025). *The Metric Dimension of the Direct Product of Three Complete Graphs: The Middle Cone Family*. DOI: [10.48550/arXiv.2507.16169](https://doi.org/10.48550/arXiv.2507.16169). URL: <https://arxiv.org/html/2507.16169v1#S5.Thmtheorem2>.

*Commentary.*

A finite set resolves the graph if for any two distinct vertices some landmark in the set gives different shortest-path distances. The metric dimension is the minimum attainable cardinality. Lean takes the infimum in the natural numbers.

**Theorem 1.3 (Exact metric dimension).**

Lean statement: `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen` (`✓ std3`). ∎

*Resolves.* `Problems/foster-greenwood-uhl-2025-k338-metric-dimension` (proved) by `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"foster-greenwood-uhl-2025-k338-metric-dimension","declaration_gid":"D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Briana Foster-Greenwood and Christine Uhl (2025). *The Metric Dimension of the Direct Product of Three Complete Graphs: The Middle Cone Family*. DOI: [10.48550/arXiv.2507.16169](https://doi.org/10.48550/arXiv.2507.16169). URL: <https://arxiv.org/html/2507.16169v1#S5.Thmtheorem2>.

*Commentary.*

Distinct vertices are at distance one when they differ in all coordinates and at distance two otherwise. In the latter case choose an intermediate vertex whose coordinate values avoid the two given values at each position.

Partition the landmarks by their third coordinate. An external cross center is a grid cell outside a fiber's projected landmarks whose row and column together cover them. Two different fibers sharing such a center give indistinguishable vertices above it. Any collection of at most two grid cells admits an external center, so the union of two distinct fiber projections has at least three cells.

A resolving set with at most fifteen landmarks then has one singleton fiber and seven two-landmark fibers. An empty fiber would force at least three landmarks in every other fiber. If the singleton projects to o, each double fiber has an external center among o and the four cells differing from o in both coordinates. This is a finite three-by-three grid calculation using compatibility with the singleton. Two double fibers must therefore share a center.

The published construction has two landmarks in a single row in each fiber. A nonlandmark's distances identify its row by which fibers give two distances of two. A fiber outside that row and outside the two tested vertices' fibers distinguishes their columns. If two nonlandmarks in the same row and column have identical profiles, distinct fibers would have to omit that same column in the same row. The table uses distinct omitted columns within each row.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metricDimension`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/K338MetricDimension.metric_dimension_eq_sixteen`
