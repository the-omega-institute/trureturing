# Diameter improvement for distance eigenvectors

## Abstract

One positive diameter correction tends to zero and bounds the square-root-normalized coordinate sum.

Section 2.3 of Dudarov et al. uses division by √n in Theorems 10 and 11. The unnumbered problem immediately afterward displays division by n. Here S denotes the coordinate sum and n denotes the number of vertices.

**Theorem 1.1 (Squared coordinate sum at positive diameter).**

$$2 d S^{2} \geq (d + 1)n + d - 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.distance_eigenvector_sq_sum_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang (2023). *On the image of graph distance matrices*. DOI: [10.48550/arXiv.2307.04740](https://doi.org/10.48550/arXiv.2307.04740). URL: <https://arxiv.org/abs/2307.04740v1>.

*Commentary.*

Native shortest-path edge counts in a finite connected simple graph give a symmetric kernel with zero diagonal, the triangle inequality and off-diagonal entries in [1, d], where d is the graph diameter. Positive diameter gives at least two vertices. Applying the distance-kernel theorem to the pointwise eigenvector equation for a nonnegative unit vector gives 2dS² ≥ (d + 1)n + d − 1.

**Definition 1.2 (Diameter correction).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.diameterImprovement`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.diameterImprovement` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang (2023). *On the image of graph distance matrices*. DOI: [10.48550/arXiv.2307.04740](https://doi.org/10.48550/arXiv.2307.04740). URL: <https://arxiv.org/abs/2307.04740v1>.

*Commentary.*

For natural d ≥ 1 the correction is f(d) = √(1 + 1/d) − 1. At diameter zero it is f(0) = √2 − 1.

**Theorem 1.3 (Square-root-normalized bound with a positive vanishing correction).**

$$(\forall k \in \mathbb{N}, 0 < f\left(k\right)) \land (\operatorname{lim}_{k\to\infty} f\left(k\right) = 0) \land \frac{1 + f\left(d\right)}{\sqrt{2}} \leq \frac{S}{\sqrt{n}} \land (d = 0 \implies \frac{1 + f\left(d\right)}{\sqrt{2}} = \frac{S}{\sqrt{n}})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.distance_eigenvector_positive_vanishing_correction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* William Dudarov, Noah Feinberg, Raymond Guo, Ansel Goh, Andrea Ottolini, Alicia Stepin, Raghavendra Tripathi, Joia Zhang (2023). *On the image of graph distance matrices*. DOI: [10.48550/arXiv.2307.04740](https://doi.org/10.48550/arXiv.2307.04740). URL: <https://arxiv.org/abs/2307.04740v1>.

*Commentary.*

The square-root radicand exceeds one for every positive diameter, and √2 − 1 > 0 at diameter zero. The reciprocal tends to zero at infinity, so continuity of the square root gives f(d) → 0. For every finite connected simple graph and every nonnegative unit distance eigenvector, including the Perron vector, the same f gives the normalized bound. At positive diameter drop d − 1 from the squared estimate, divide by 2dn and take nonnegative square roots. At diameter zero the graph is a singleton, with S = 1 and equality. Dudarov et al.'s Theorem 11 gives the stronger bound 4/(3√2) at diameter two.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.diameterImprovement`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.distance_eigenvector_positive_vanishing_correction`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.distance_eigenvector_sq_sum_lower_bound`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/PerronDiameter/CoordinateBounds](CoordinateBounds.md)
