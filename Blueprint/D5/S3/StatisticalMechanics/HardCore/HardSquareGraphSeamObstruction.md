# Graph-height seam obstruction

## Abstract

Column exclusion and the ordered face identity force one entry of three analytic families to vanish on the entire parameter-pair domain.

**Definition 1.1 (Independent-set heights).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Height`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Height` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

For a simple graph G, a height is a subset of its vertex set satisfying Mathlib's independent-set predicate. When the vertex type is finite, every independent set occurs exactly once in the height sum.

**Definition 1.2 (Vacant height).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.empty`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.empty` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

The independent set containing no vertices.

**Definition 1.3 (Single occupied vertex).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.singleton`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.singleton` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

The independent set containing just the given vertex x.

**Definition 1.4 (Ordered face weights).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Weight`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Weight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

A weight maps four heights to a complex number in row-major order, with the two top-row heights followed by the two bottom-row heights.

**Definition 1.5 (Two-parameter face family).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Family`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Family` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

A family assigns a weight to every ordered pair of complex parameters.

**Definition 1.6 (Vertical exclusion).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.ColumnSupported`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.ColumnSupported` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

A face weight vanishes if either of its two vertical columns contains intersecting heights.

**Definition 1.7 (Ordered face identity).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.EqAt`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.EqAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

At the boundary (a,b,c,d,e,f), sum P[f,g;a,b] Q[e,d;f,g] R[d,c;g,b] over all heights g. The right side of equation (2.2) is the same sum over g of R[e,g;f,a] Q[g,c;a,b] P[e,d;g,c], multiplied by a complex unit.

**Definition 1.8 (Separate holomorphy).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.SeparatelyHolomorphic`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.SeparatelyHolomorphic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

With either parameter fixed in the domain and all four heights fixed, the entry is complex differentiable on the domain in the other parameter.

**Definition 1.9 (Selected face entry).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.entry`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.entry` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

Fix the four heights of a face in a family to obtain its scalar function of the two ordered parameters.

**Definition 1.10 (Identical entry vanishing).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.VanishesOn`

*Formalization.* `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.VanishesOn` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

The scalar function has value zero at every ordered pair of points of the domain.

**Theorem 1.11 (Three-family entry obstruction).**

Lean statement: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.result`

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gabriel Ortega; Eliecer Peña-Ancavil (2026). *A local Yang–Baxter obstruction for the hard-square model*. DOI: [10.48550/arXiv.2611.06780](https://doi.org/10.48550/arXiv.2611.06780). URL: <https://arxiv.org/abs/2611.06780v1>.

*Commentary.*

Let G be a finite simple graph, L and M independent heights whose union is the full vertex set, and x a vertex of L. Let Ω be a connected open subset of the complex plane, and P, Q and R separately holomorphic face families on Ω. Assume P and Q satisfy vertical exclusion at every parameter pair. For all p,q,r in Ω, there is a complex unit ρ for which the ordered identity holds at every boundary with weights P(p,q), Q(p,r), R(q,r). Then at least one of the entries P[L,0;0,M], Q[0,L;L,0], R[L,{x};0,M] vanishes on all of Ω × Ω, where 0 denotes the empty height.

At the ordered boundary (0,M,{x},L,0,L), the left P and Q factors impose disjointness of g from both M and L. Their union covers the vertices, so only the empty height can survive. The right P factor has vertical column (L,{x}), which intersects at x, so every right summand vanishes. Consequently the product of the three selected entries at (p,q), (p,r), (q,r) is zero throughout Ω cubed.

Suppose the three scalar entry functions A, B, C each have a nonzero witness somewhere in Ω × Ω. The one-variable analytic identity theorem first supplies p with A(p,q₀) and B(p,r₁) nonzero. Holding this p fixed supplies r with B(p,r) and C(q₂,r) nonzero. Holding p and r fixed supplies q with A(p,q) and C(q,r) nonzero. This gives a triple with nonzero product and contradicts the selected boundary identity.

An independent bipartition of the graph supplies the required covering. For a forbidden ordered seam S with (L × {x}) ∩ S empty, the horizontal pairs in the three displayed entries are admissible. The proof uses vertical exclusion for P and Q alone and needs neither disjointness of L and M nor any restriction on S or R. In the mixed-support setting of Question 5.2, the intertwiner must satisfy vertical exclusion on all four edges. Its top edge (L,{x}) already forces the displayed R entry to vanish.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.ColumnSupported`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.EqAt`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Family`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Height`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.SeparatelyHolomorphic`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.VanishesOn`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.Weight`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.empty`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.entry`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.result`
- Truth anchor: `D5/S3/StatisticalMechanics/HardCore/HardSquareGraphSeamObstruction.singleton`
