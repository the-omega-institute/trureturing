# Binary hyperplane sections and their incidences

## Abstract

Binary hyperplane sections and their incidences.

**Definition 1.1 (Dim).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.dim`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.dim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The dimension of a subspace is its vector dimension over the binary field.

**Definition 1.2 (Points).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The projective points of a subspace are its nonzero vectors, each of which represents a unique one-dimensional subspace.

**Theorem 1.3 (Card points).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_points`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_points` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A binary vector space of dimension d has 2 to the power d minus one projective points.

**Theorem 1.4 (Points mono).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points_mono` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Containment of subspaces implies containment of their point sets.

**Theorem 1.5 (Points inf).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points_inf`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points_inf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The points of an intersection are the intersection of the corresponding point sets.

**Theorem 1.6 (Is line points).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.isLine_points`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.isLine_points` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The nonzero vectors of a two-dimensional binary subspace form a projective line.

**Definition 1.7 (Section).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Section`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Section` (`✓ std3`).

*Citation.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A section consists of three-dimensional blocks, with pairwise intersection dimension at most one and exactly five blocks through each nonzero vector. The ambient dimension is specified where the section is used.

**Definition 1.8 (Inner).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.inner`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.inner` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The inner blocks of a subspace are the blocks it contains.

**Definition 1.9 (Outer).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.outer`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.outer` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The outer blocks of a subspace are the blocks it does not contain.

**Definition 1.10 (Focus).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Focus`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Focus` (`✓ std3`).

*Citation.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A focus is a nonzero point of a five-dimensional subspace that lies in every inner block.

**Definition 1.11 (Foci).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.foci`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.foci` (`✓ std3`).

*Citation.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The focal points are the vectors that are a focus of some five-dimensional subspace.

**Definition 1.12 (Nonfocal).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.nonfocal`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.nonfocal` (`✓ std3`).

*Citation.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The nonfocal points are the nonzero vectors outside the set of foci.

**Definition 1.13 (Bound42).**

$$\forall \left(V : \operatorname{Type}\right), [\operatorname{AddCommGroup}\left(V\right)] [\operatorname{Module}\left(\operatorname{ZMod}\left(2\right), V\right)] [\operatorname{Fintype}\left(V\right)] \operatorname{finrank}\left(\operatorname{ZMod}\left(2\right), V\right) = 6 \Rightarrow \forall \left(K : \operatorname{Section}\left(V\right)\right), 42 \le\operatorname{card}\left(\operatorname{nonfocal}\left(K\right)\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Bound42` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

For a binary ambient space of dimension six, every section has at least 42 nonfocal points.

**Theorem 1.14 (Card point block inf).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_point_block_inf`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_point_block_inf` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Distinct blocks have at most one common projective point.

**Theorem 1.15 (Inf dim outer).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.inf_dim_outer`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.inf_dim_outer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

An outer block cuts a five-dimensional subspace in a two-dimensional subspace of a six-dimensional section.

**Theorem 1.16 (Card blocks).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_blocks` (`✓ std3`). ∎

*Citation.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A six-dimensional section has 45 blocks by double counting incidences with points.

**Theorem 1.17 (Card inner outer).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_inner_outer`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_inner_outer` (`✓ std3`). ∎

*Citation.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A five-dimensional subspace of a six-dimensional section has five inner blocks and 40 outer blocks.

**Theorem 1.18 (Focus blocks inner).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.focus_blocks_inner`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.focus_blocks_inner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The inner blocks of a beta-flat are precisely the five blocks through its focus.

**Theorem 1.19 (Focus inner cover).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.focus_inner_cover`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.focus_inner_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The inner blocks of a beta-flat cover its points.

**Definition 1.20 (Traces).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The actual trace family consists of the point sets of the intersections of outer blocks with the flat.

**Theorem 1.21 (Traces avoid focus).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces_avoid_focus`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces_avoid_focus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The actual traces of the outer blocks avoid the focus of a beta-flat.

**Theorem 1.22 (Flat count impossible).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.flat_count_impossible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.flat_count_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

If every exterior point misses at least two radical pairs and each of at most four wholly nonfocal pairs is missed by at most eight exterior points, the two incidence counts contradict one another over 32 exterior points.

**Definition 1.23 (Eligible lines).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.eligibleLines`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.eligibleLines` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The geometrically eligible traces are the lines in the flat avoiding the focus that do not lie in an inner block.

**Theorem 1.24 (Mem eligible lines).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.mem_eligibleLines`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.mem_eligibleLines` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A geometrically eligible line comes from a two-dimensional subspace in the flat that avoids the focus and is contained in no inner block.

**Theorem 1.25 (Traces eligible).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces_eligible`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces_eligible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Every actual trace of a beta-flat satisfies geometric eligibility.

**Theorem 1.26 (Flat traces rigid).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.flat_traces_rigid`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.flat_traces_rigid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The actual traces equal the eligible isotropic lines if their point degrees agree and the small set of nonfocal points contains the support of their difference. The alternating form supplies the quadratic refinement for the trace trade.

**Definition 1.27 (Outside).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.outside`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.outside` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The exterior points are the nonzero ambient vectors outside the flat.

**Definition 1.28 (Neighborhood).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.neighborhood`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.neighborhood` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The exterior neighbourhood of a flat point consists of the exterior points sharing an outer block with it.

**Theorem 1.29 (Card outside).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_outside`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A five-dimensional subspace in dimension six has 32 exterior points.

**Theorem 1.30 (Neighborhood subset).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.neighborhood_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.neighborhood_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Every member of the exterior neighbourhood lies outside the flat.

**Theorem 1.31 (Card neighborhood).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_neighborhood`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_neighborhood` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A flat point distinct from its focus has an exterior neighbourhood of size 16.

**Theorem 1.32 (Card nonfocal in flat).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_nonfocal_in_flat`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_nonfocal_in_flat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

When the 22 foci lie in a beta-flat, precisely nine points of the flat are nonfocal.

**Theorem 1.33 (Disjoint neighborhood of focal).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.disjoint_neighborhood_of_focal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.disjoint_neighborhood_of_focal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The two neighbourhoods of a radical pair are disjoint if one member of the pair is focal and the focal functional rules out an outer block meeting both incidences.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Bound42`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Focus`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.Section`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_blocks`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_inner_outer`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_neighborhood`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_nonfocal_in_flat`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_outside`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_point_block_inf`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.card_points`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.dim`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.disjoint_neighborhood_of_focal`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.eligibleLines`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.flat_count_impossible`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.flat_traces_rigid`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.foci`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.focus_blocks_inner`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.focus_inner_cover`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.inf_dim_outer`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.inner`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.isLine_points`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.mem_eligibleLines`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.neighborhood`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.neighborhood_subset`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.nonfocal`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.outer`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.outside`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points_inf`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.points_mono`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces_avoid_focus`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/SectionGeometry.traces_eligible`
- Dependency: [D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades](LineTrades.md)
