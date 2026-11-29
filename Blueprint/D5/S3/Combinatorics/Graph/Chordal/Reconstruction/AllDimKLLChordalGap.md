# König–Lewis–Lin bounds for chordal reconstruction

## Abstract

The König–Lewis–Lin bound holds for every finite chordal graph with gains in a real normed space of dimension at least two. The planar bound is sharp. In every higher dimension one positive margin works for all norms and all finite chordal graphs.

Fix a real normed space of dimension d and a finite chordal graph G. An admissible gain satisfies g(y,x) = −g(x,y) on edges and the norm of g(x,y) + g(y,z) + g(z,x) is at most one on every triangle. The residual for a potential p on an edge xy is the norm of g(x,y) + p(x) − p(y). The upper bounds choose a potential for each graph and gain and control every edge. In the strict bound, the margin is fixed by d before choosing the space, graph, or gain.

**Theorem 1.1 (From spherical moments to a chordal fit).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.reconstruction_le_of_spherical_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.reconstruction_le_of_spherical_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Minimize the supremum norm of the edge residual over the image of the gradient map. A norming functional on the quotient gives an annihilating collection of edge functionals with total dual norm at most one.

Apply scalar chordal reconstruction to each normalized edge functional. The weighted map to the finite Euclidean edge space has a range of dimension at most the ambient dimension. An orthonormal basis of this range gives a Parseval identity for the rows. Its kernel is the kernel of the normalized observations on all coordinates with positive weight.

Conservation cancels the contribution of scalar potentials in the trace. The resulting double sum is bounded by the weighted absolute inner products of the normalized rows. Cauchy–Schwarz bounds the squared total weight by the ambient dimension. The Parseval identity and the arithmetic–geometric mean inequality bound the quadratic moment by one.

**Theorem 1.2 (Universal upper bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_reconstruction_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_reconstruction_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite chordal graph with unit triangle curls has a fit with residual at most (2 + (d − 1) √(d + 2)) / (d + 1) in a real normed space of dimension d ≥ 2.

Subtract the trace terms from the fourth tensor power of a unit vector. Pairing the resulting traceless symmetric tensors gives the monic degree-four zonal harmonic. Its weighted pair average is a squared norm.

At s = 1 / √(d + 2), the difference between the quartic majorant and the absolute correlation has the factorization c(1 − t)(t − s)²(t + 1 + 2s) for t between zero and one. The harmonic and the two moment caps give the stated coefficient.

**Theorem 1.3 (The planar upper bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_dim_two_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_dim_two_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At dimension two, the König–Lewis–Lin expression is 4/3. The hexagonal witnesses approach 4/3 from below on finite chordal path powers.

**Theorem 1.4 (Nonsquare and even-square gaps).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_nonsquare_or_even_square`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_nonsquare_or_even_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d ≥ 4, the scope is nonsquare d + 2 or d + 2 equal to the square of an even integer. Put D = d + 2, q = √D, L = ceil(log₂ d) + 2, and n = 2d + 1 for d < 64 and Ld + 1 otherwise. Let c = 1/(2s(1+s)²) with s = 1/q.

For d < 64 the width w is 1/(100 n D (n² + D)) and the margin is c w² ((d − 3)/(2D) − 2dsw). For d ≥ 64 the width is 1/(100 D ceil(√n)) in the nonsquare case and 1/(100 q ceil(√n)) in the even-square case. The margin is then c w²/(5L).

The large-dimension margins are bounded below by 1/(3200000 q⁵ L²) for nonsquares and 1/(3200000 q³ L²) for even squares. In either case the residual is at most K_d minus the given positive margin.

Use a graph on the spherical directions whose edges record absolute correlations in a band about s. The signed matrix of a clique has zero diagonal and entries ±1 elsewhere. A Gram matrix of rank at most d approximates its scalar shift.

Squared overlaps of orthonormal bases give a fractional selection of small shifted eigenvalues from the nullspace of the Gram matrix. A subset of the same cardinality has no larger squared cost.

For nonsquare d + 2, the conjugate eigenvalues ±√(d + 2) have equal multiplicity. The nonzero eigenvalues of the integer matrix obtained by squaring and shifting have an absolute product of at least one. For an even square, reduction modulo two bounds the multiplicity of the negative square root by one, and the shifted integer matrix gives the corresponding product bound.

At the specified widths, the near factors and the row-sum bounds would force the nonzero product below one. Excluding the clique bounds its total pair weight by Motzkin–Straus. The quartic slack outside the band then yields the positive margin seidelGap.

**Theorem 1.5 (A uniform rate in dimensions at least four other than seven).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_of_four_le_ne_seven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_of_four_le_ne_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For d ≥ 4 with d ≠ 7, spectral integrality or the square-parameter estimate gives residual at most K_d − 1/(2¹⁰⁰ (√(d + 2))⁷).

**Theorem 1.6 (The gap in dimension seven).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_dim_seven`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_dim_seven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dimension-seven fit has residual at most 5/2 − 1/4800².

A trace within 1/4800² of the bound selects 28 anchors with correlations near one third in absolute value. The signed integer Gram matrix has an even quadratic defect. The squared correlation error bounds each defect strictly below the spacing between even integers, forcing the rounded matrix to be a tight-frame Gram matrix.

The localized fourth moment bounds the mass of every near-parallel cluster. Pair energy controls the centroid Gram matrix and the variance within each cluster. Projection onto the exact frame's row space gives an invertible linear alignment and bounds the sum of the squared alignment errors by one eighth of the squared Gram error.

In the exact frame norm, weighted scalar cycle decomposition bounds the reconstruction residual by (5/2)(1 − 1/300). The transfer uses the common spherical budget for the radial and angular losses to preserve the stated margin.

**Theorem 1.7 (The gap in dimension three).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_dim_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_dim_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational margin 10⁻⁷⁵ below the golden ratio holds uniformly for finite chordal graphs and three-dimensional real norms.

Two anchored correlations determine the six possible lines in the exact icosahedral frame. Bounds on the two anchor evaluations and the normal coordinate give a quantitative covering radius. The localized fourth moment supplies positive mass on every line.

The scalar residuals along a frame constrain how often the label can change around chordal cycles. The frame estimate and directional approximation give the uniform margin.

**Theorem 1.8 (A uniform lower bound for the gap).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_omega_d_neg_seven_halves`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_omega_d_neg_seven_halves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The gap is bounded below by 10⁻⁷⁵ times (d + 2) to the power −7/2 for every d ≥ 3.

Use the arithmetic widths when d + 2 is nonsquare or an even square. For odd q ≥ 5, the dimension d = q² − 2 is at least twenty-three, so the dimension-independent reconstruction bound of four first gives a gap of at least one tenth. This implies the odd-square margin 1/(2⁴²q⁷). Combining these cases with the two exceptional margins gives the uniform coefficient.

**Theorem 1.9 (Strict improvement in every dimension above two).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_strict_gap_all_dim_ge_three`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_strict_gap_all_dim_ge_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each integer d ≥ 3, the uniform rate gives a positive margin depending only on d.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_dim_two_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_dim_seven`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_dim_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_nonsquare_or_even_square`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_of_four_le_ne_seven`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_gap_omega_d_neg_seven_halves`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_reconstruction_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.kll_chordal_strict_gap_all_dim_ge_three`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/AllDimKLLChordalGap.reconstruction_le_of_spherical_bound`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Hexagon](KLLGap/Hexagon.md)
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/HighDimension](KLLGap/HighDimension.md)
