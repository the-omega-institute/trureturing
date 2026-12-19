# Vertex denominator and lattice Gorensteinness

## Abstract

Retained capacities determine the exact denominator and the ordinary lattice Gorenstein class.

Problem 5 asks which compression and Gorenstein results survive for periodic or finite-alphabet capacities. The question uses equal nonnegative blocks of size a ≥ 1 on paths with m ≥ 2 or labeled cycles with m ≥ 3. The linked results apply the geometric and counting conclusions to arbitrary finite words with positive real capacities on the active edges. The arithmetic classifications use positive rational capacities.

The surviving height compression counts actual lattice points at each nonnegative integer dilation q. With H at least all active floored thresholds, the height states are 0 through H. Each transition at edge e admits r+s ≤ floor(q bₑ) and weights the destination s by the number of weak compositions into a parts. The ordered path product uses the initial weight row and the all-ones column. The cyclic trace includes the closing edge and counts labeled cycles.

At fixed dilation, each residue of a nonempty periodic word has rational edge-length series with denominator det(I−yᵖM), where M is the period product and p the period length. Summing over all words on a finite labeled alphabet gives denominator det(I−yA), where A is the sum of its letter transitions. Both denominators have constant coefficient one. Paths start at one edge and cycles at three. A single infinite word over capacities 1 and 2 can have a nonrational path-prefix series at block size and dilation one.

Terminal path bounds remain. Another edge remains precisely when its capacity is less than the sum of its two neighbors. The retained bounds and coordinate nonnegativity give the facets. The codegree is floor(2a/min bₑ)+1. At positive integer shift c, the interiors of the integer dilates translate from the closed lattice sets exactly with center one and c uₑ = 2a vₑ + 1 for every retained reduced capacity uₑ/vₑ. The rational vertex denominator and the ordinary lattice case are given below. General rational h-star symmetry, unimodality and gamma-nonnegativity, exact Ehrhart quasiperiods, and rational-dilate gradings are separate questions.

**Theorem 1.1 (Lattice convex hull).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_convexHull`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_convexHull` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A dilation is the convex hull of finitely many integer points exactly when every extreme point has integral coordinates. Boundedness makes the integral extreme set finite.

**Theorem 1.2 (Exact denominator).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A positive integer dilation has integral vertices exactly when its scale is a multiple of the denominator. The denominator is the least common multiple of the retained rational denominators. It doubles when all cyclic edges are retained, the number of blocks is odd, the all-tight scaled heights are feasible, and the total scaled capacity is odd. The bound on every retained edge is attained at an extreme point of its exposed face.

**Theorem 1.3 (Ordinary lattice Gorenstein classification).**

Lean statement: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff` (`✓ std3`). ∎

*Resolves.* `Problems/jiang-yang-zhong-2026-periodic-block-capacities` (proved) by `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.alphabet_path_cycle_rational` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetCycleSeries` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetPathSeries` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.coordinate_face_finrank` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.retained_face_finrank` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_dilate_eq_heightSum` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_heightFiber` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.codegree_eq` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integerTranslation_iff` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integralCapacity_translation_iff` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.translation_is_codegree` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_cycleResidue` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_pathResidue` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_periodicResidue_other` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_residue_rational` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.exists_nonrational_binaryPrefix` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.edge_redundant_iff` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.exists_retained_minimum` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_polytope_iff_retained` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate` and `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.alphabet_path_cycle_rational","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetCycleSeries","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/AlphabetTransfer.coeff_alphabetPathSeries","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.coordinate_face_finrank","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/FacetDimension.retained_face_finrank","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_dilate_eq_heightSum","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.card_heightFiber","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.codegree_eq","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integerTranslation_iff","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.integralCapacity_translation_iff","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation.translation_is_codegree","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_cycleResidue","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_pathResidue","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.coeff_periodicResidue_other","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PeriodicTransfer.periodic_residue_rational","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/PrefixNonrational.exists_nonrational_binaryPrefix","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.edge_redundant_iff","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.exists_retained_minimum","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.mem_polytope_iff_retained","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_cycle_dilate","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"jiang-yang-zhong-2026-periodic-block-capacities","declaration_gid":"D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer.card_path_dilate","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Xinru Jiang, Shuai Yang, Yueming Zhong (2026). *Transfer Matrices and Ehrhart Theory for Path and Cyclic Block Polytopes*. DOI: [10.48550/arXiv.2607.22008](https://doi.org/10.48550/arXiv.2607.22008). URL: <https://arxiv.org/abs/2607.22008v1>.

*Commentary.*

A polytope is lattice Gorenstein exactly when all retained capacities equal a positive divisor of twice the block size plus one and the retained graph avoids the full odd cycle. For a full odd cycle and this constant capacity, half that capacity in every block is a feasible nonintegral vertex height.

## References

- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_convexHull`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeAt_iff_denominator_dvd`
- Truth anchor: `D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.latticeGorenstein_iff`
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation](IntegerTranslation.md)
- Dependency: [D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights](TightHeights.md)
