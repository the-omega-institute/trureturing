# Exact Euclidean boundary dimension and Frank et al. Conjecture 1.2

## Abstract

Exact real tile boundary dimension, strictness, limit, and component attainment.

For natural k write M=3k+1 and let K_k be the real base-three tile of the digits {-1,0,M}. Let O_s be K_k intersected with K_k+s and rho_k the spectral radius of the folded core with heights 1 through floor(M/2). The exact definitions are `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile`, `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap`, and `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius`.

**Theorem 1.1 (An actual overlap gives the spectral lower bound).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_overlap_dimH_ge_contactRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_overlap_dimH_ge_contactRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every positive k, some signed core displacement s has Hausdorff dimension at least log(rho_k)/log(3). The nonnegative folded spectral weight lifts to a signed weight, giving a labelled path law starting at a positive state. Its exponential cylinder bound and the uniform Euclidean multiplicity estimate give the lower bound.

**Theorem 1.2 (The spectral upper bound on every nonzero overlap).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_overlap_le_contactRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_overlap_le_contactRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For k>0 and any nonzero integer s, dimH O_s ≤ log(rho_k)/log(3). For a core state the exact depth-n forward label counts are bounded by row sums of the nth folded matrix power. For any d > log(rho_k)/log(3), choose rho_k < q < 3^d. Gelfand’s formula bounds the counts by q^n eventually. The cylinder diameter is diam K_k·3^(-n), so the d-dimensional cover sums tend to zero.

If a terminal state lies outside the signed core, its nonzero overlap is empty or a singleton. The resulting finite-word images form a countable exceptional set of dimension zero. The countable exception and core covers give the stated bound.

**Theorem 1.3 (Order zero has zero boundary dimension).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

At k=0 the digit set is {-1,0,1}. The core is empty and the nonzero overlaps consist only of singleton endpoints. The exact frontier decomposition gives dimension zero.

**Theorem 1.4 (Order-zero radius).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.contactRadius_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.contactRadius_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The folded core matrix has empty index type at k=0 and contactRadius(0)=0.

**Theorem 1.5 (Exact logarithmic dimension identity).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_eq_contactRadius_all`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_eq_contactRadius_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every natural k, dimH(frontier(tile k)) equals ENNReal.ofReal(log(contactRadius(k))/log(3)). For k>0 the radius is at least two, so this is the ordinary nonnegative real expression log(rho_k)/log(3).

The finite frontier union of actual integer overlaps and the Euclidean spectral upper and lower bounds give equality. The k=0 case combines the zero-radius and zero-dimension theorems with Lean’s totalized Real.log(0)=0. The positive-order identity is the contact-dimension formula for this source family, established here by the real cylinder covers and mass estimate.

**Theorem 1.6 (Every finite order has boundary dimension below one).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_lt_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_lt_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every natural k the real frontier dimension is strictly less than one. At positive k the radius is strictly less than three, is at least two, and the exact logarithmic identity gives the strict inequality. At zero the dimension is zero.

**Theorem 1.7 (Conjecture 1.2 for both parities).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_tendsto_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_tendsto_one` (`✓ std3`). ∎

*Resolves.* `Problems/frank-2026-digit-tile-boundary-dimension-limit` (proved) by `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_tendsto_one`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"frank-2026-digit-tile-boundary-dimension-limit","declaration_gid":"D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_tendsto_one","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For the actual tile with digit set {-1,0,3k+1}, the function k ↦ dimH(frontier(tile k)) tends to one on the natural-number atTop filter. This specializes to all positive orders of Conjecture 1.2. The dimension is Mathlib’s Hausdorff dimension for the usual real metric.

Uniform reverse survival gives rho_k ≥ 3·(2/3)^(1/T) for T=floor(log_3(3k+1)) at every positive k. Since T tends to infinity and rho_k≤3, the radius tends to three. The Euclidean lower dimension bound tends to one by continuity of log at three, while dimH of the real line is one. Equivalently, the exact formula yields a lower bound of 1-log(3/2)/(T log 3) and the strict pointwise upper bound. Both parities are included without a monotonicity assumption.

The family, contact-graph framework, spectral dimension formula and conjecture are attributed to the cited source and its references. The uniform word estimate and direct Euclidean mass proof settle this precise statement in Lean. The cited source itself points to Keesling [12, Section 2]. Exact coverage of this family in the unavailable full examples section and worldwide priority remain unverified.

**Definition 1.8 (Integer states of a strongly connected signed block).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.signedComponentStates`

*Formalization.* `D5/S3/Geometry/FrankTiles/BoundaryDimension.signedComponentStates` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Take the integer values of all signed-core vertices in the strongly connected component of the specified vertex of signedContactMatrix(k).

**Theorem 1.9 (A maximal-component probability).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_maximal_signedComponent_probability`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_maximal_signedComponent_probability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For k>0 there exist a signed component of radius rho_k, an initial displacement s inside its state set, and a probability μ on actual signed paths there with every labelled length-n cylinder of mass at most C·rho_k^(-n) for some finite nonnegative C. The positive Perron vector on the maximal component, extended by zero outside it, provides the row weight for the path measure.

**Theorem 1.10 (A signed overlap attains the full dimension).**

Lean statement: `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_maximal_signedComponent_overlap_dimH_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_maximal_signedComponent_overlap_dimH_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every positive k, a signed component with spectral radius rho_k contains a signed displacement s for which dimH O_s = ENNReal.ofReal(log(rho_k)/log(3)). Apply the maximal-component probability and Euclidean mass estimate for the lower bound and the overlap cover estimate for the upper bound.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.contactRadius_zero`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_eq_contactRadius_all`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_lt_one`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_tendsto_one`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_frontier_zero`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.dimH_overlap_le_contactRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_maximal_signedComponent_overlap_dimH_eq`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_maximal_signedComponent_probability`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.exists_overlap_dimH_ge_contactRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/BoundaryDimension.signedComponentStates`
- Truth anchor: `D5/S3/Geometry/FrankTiles/ContactRadius.contactRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.overlap`
- Truth anchor: `D5/S3/Geometry/FrankTiles/IntegerOverlaps.tile`
- Dependency: [D5/S3/Geometry/FrankTiles/OverlapCovers](OverlapCovers.md)
- Dependency: [D5/S3/Geometry/FrankTiles/PathMeasure](PathMeasure.md)
- Dependency: [D5/S3/Geometry/FrankTiles/PerronComponents](PerronComponents.md)
- Dependency: [D5/S3/Geometry/FrankTiles/SignedContactMatrix](SignedContactMatrix.md)
