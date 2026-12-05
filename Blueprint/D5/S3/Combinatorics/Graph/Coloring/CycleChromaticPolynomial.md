# Edge-glued cycles at the clique threshold

## Abstract

The ordinary chromatic polynomial of a cycle assembly is given by the normalized factor of each piece.

**Theorem 1.1 (The chromatic polynomial of a cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.chromaticPolynomial_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.chromaticPolynomial_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

Fix distinct colors at the endpoints of a path of a steps. The count of extensions satisfies q₀=0 and qₐ₊₁=(x−1)ᵃ−qₐ because adding the final color excludes precisely the paths already ending in it. Choosing the two distinct colors contributes x(x−1).

**Definition 1.2 (Cycles attached along edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.EdgeCycleAssembly`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.EdgeCycleAssembly` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

Start with one edge. Each step identifies a labelled edge of the existing graph with a labelled edge of an incoming cycle of length at least four, keeping all other vertices of the incoming cycle fresh.

**Theorem 1.3 (Exact classification for the ordinary chromatic polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.edge_glued_cycle_classification`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.edge_glued_cycle_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

The clique number is two. The midpoint inequality at every real center at least the clique number holds exactly when the number of odd-length attachment pieces is odd or all pieces are squares and there are at most two. The clique gluing identity yields the polynomial product by canceling the initial-edge factor at each step.

**Theorem 1.4 (A uniform obstruction for long even cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.even_cycle_chromatic_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.even_cycle_chromatic_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

The ordinary chromatic polynomial of every even cycle of length at least six has negative midpoint deficit at the same real argument x=9/4.

**Theorem 1.5 (Endpoint, equality, and failure for the graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.edge_glued_cycle_boundaries`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.edge_glued_cycle_boundaries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

For real centers at least two, an odd number of odd pieces gives equality only at two. At most two squares give strict positivity for every real center at least two. A positive even number of odd pieces fails immediately to the right of two. In the all-even case outside the square exception the deficit is negative at 9/4. At two itself the deficit equals four when there are no odd pieces and zero otherwise.

**Definition 1.6 (Mixed clique and cycle assemblies).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.CycleCliqueAssembly`

*Formalization.* `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.CycleCliqueAssembly` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

Start at a vertex. Attach a complete graph along a nonempty proper clique, or a cycle of length at least four along a vertex or an edge.

**Theorem 1.7 (Strictness at clique number at least three).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.mixed_cycle_clique_chromatic_midpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.mixed_cycle_clique_chromatic_midpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Meiqiao Zhang and Fengming Dong (2026). *A sharp form of Welsh’s log-concavity inequality for chromatic polynomials*. DOI: [10.48550/arXiv.2611.32465](https://doi.org/10.48550/arXiv.2611.32465). URL: <https://arxiv.org/abs/2611.32465v1>.

*Commentary.*

Every mixed assembly with clique number at least three has positive midpoint deficit at each real center at least its clique number. The clique gluing identity gives the normalized cycle factors and a consecutive block of linear factors for each complete piece.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.CycleCliqueAssembly`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.EdgeCycleAssembly`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.chromaticPolynomial_cycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.edge_glued_cycle_boundaries`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.edge_glued_cycle_classification`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.even_cycle_chromatic_obstruction`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/CycleChromaticPolynomial.mixed_cycle_clique_chromatic_midpoint`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/SimpleChromaticPolynomial](SimpleChromaticPolynomial.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/ZhangDongCycleFactors](ZhangDongCycleFactors.md)
