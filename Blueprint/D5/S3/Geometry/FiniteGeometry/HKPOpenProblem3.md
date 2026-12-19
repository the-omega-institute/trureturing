# The mean number of external lines in a finite projective plane

## Abstract

The mean non-hitting index has asymptotic constant 2/e under both uniform sampling laws in Open problem 3.

**Definition 1.1 (Uniform projective point sets).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.pointMean`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.pointMean` (`✓ std3`).

*Citation.* Sophie Huczynska, Lukas Klawuhn, Maura B. Paterson (2025). *The Intersection Distribution: New Results and Perspectives*. DOI: [10.48550/arXiv.2510.04675](https://doi.org/10.48550/arXiv.2510.04675). URL: <https://arxiv.org/abs/2510.04675v2>.

*Commentary.*

For a finite field K of order q, choose uniformly among all unordered sets of q+1 distinct points of PG(2,K). The rational mean counts projective lines disjoint from the sample. Points and line coefficients are nonzero triples up to scale, and incidence is the vanishing of the dot product.

**Definition 1.2 (Uniform functions with the projective point at infinity).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.functionMean`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.functionMean` (`✓ std3`).

*Citation.* Sophie Huczynska, Lukas Klawuhn, Maura B. Paterson (2025). *The Intersection Distribution: New Results and Perspectives*. DOI: [10.48550/arXiv.2510.04675](https://doi.org/10.48550/arXiv.2510.04675). URL: <https://arxiv.org/abs/2510.04675v2>.

*Commentary.*

For a finite field K, choose uniformly among all functions f from K to K. The sample consists of the points [x:f(x):1] for x in K and the common point [0:1:0]. The rational mean counts projective lines disjoint from this sample.

**Theorem 1.3 (Exact means for every finite field).**

$$\forall \left(K : Type\right), [\operatorname{Field}\left(K\right)] [\operatorname{Fintype}\left(K\right)] \operatorname{let} q := \operatorname{card}\left(K\right), \operatorname{let} N := q^{2} + q + 1, \left(\operatorname{pointMean}\left(K\right) = \operatorname{toRat}\left(N\right) \cdot \frac{\operatorname{toRat}\left(\operatorname{choose}\left(q^{2}, q + 1\right)\right)}{\operatorname{toRat}\left(\operatorname{choose}\left(N, q + 1\right)\right)}\right) \land \left(\operatorname{functionMean}\left(K\right) = \operatorname{toRat}\left(q\right)^{2} \cdot \left(1 - \frac{1}{\operatorname{toRat}\left(q\right)}\right)^{q}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.exactMeans` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sophie Huczynska, Lukas Klawuhn, Maura B. Paterson (2025). *The Intersection Distribution: New Results and Perspectives*. DOI: [10.48550/arXiv.2510.04675](https://doi.org/10.48550/arXiv.2510.04675). URL: <https://arxiv.org/abs/2510.04675v2>.

*Commentary.*

Write q for the order of K and N for q²+q+1. By linearity of expectation, sum the avoidance probability over the lines. Each line contains q+1 points, so the point-set probability is the ratio of the two subset counts.

Every line containing [0:1:0] meets the function sample. All other lines correspond bijectively to the q² slope–intercept pairs (a,b). For each pair, avoiding the line forbids only the value ax+b at input x. The uniform function law factors as the product of the uniform laws at individual inputs.

**Theorem 1.4 (Both normalized means converge to 2/e).**

$$\forall \left(I : Type\right), \forall \left(l : \operatorname{Filter}\left(I\right)\right), \forall \left(K : I \to Type\right), [\forall \left(i : I\right), \operatorname{Field}\left(K\left(i\right)\right)] [\forall \left(i : I\right), \operatorname{Fintype}\left(K\left(i\right)\right)] \operatorname{Tendsto}\left(\left(i \mapsto \operatorname{card}\left(K\left(i\right)\right)\right), l, atTop\right) \Rightarrow \left(\operatorname{Tendsto}\left(\left(i \mapsto \frac{\operatorname{toReal}\left(\operatorname{pointMean}\left(K\left(i\right)\right)\right)}{\frac{\operatorname{toReal}\left(\operatorname{card}\left(K\left(i\right)\right)\right) \cdot \left(\operatorname{toReal}\left(\operatorname{card}\left(K\left(i\right)\right)\right) - 1\right)}{2}}\right), l, \operatorname{nhds}\left(\frac{2}{\operatorname{exp}\left(1\right)}\right)\right) \land \operatorname{Tendsto}\left(\left(i \mapsto \frac{\operatorname{toReal}\left(\operatorname{functionMean}\left(K\left(i\right)\right)\right)}{\frac{\operatorname{toReal}\left(\operatorname{card}\left(K\left(i\right)\right)\right) \cdot \left(\operatorname{toReal}\left(\operatorname{card}\left(K\left(i\right)\right)\right) - 1\right)}{2}}\right), l, \operatorname{nhds}\left(\frac{2}{\operatorname{exp}\left(1\right)}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.openProblem3` (`✓ std3`). ∎

*Resolves.* `Problems/huczynska-klawuhn-paterson-2025-open-problem-3` (proved) by `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.openProblem3`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"huczynska-klawuhn-paterson-2025-open-problem-3","declaration_gid":"D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.openProblem3","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sophie Huczynska, Lukas Klawuhn, Maura B. Paterson (2025). *The Intersection Distribution: New Results and Perspectives*. DOI: [10.48550/arXiv.2510.04675](https://doi.org/10.48550/arXiv.2510.04675). URL: <https://arxiv.org/abs/2510.04675v2>.

*Commentary.*

Open problem 3 in §5, p. 34, asks for the constant in the mean non-hitting index relative to q(q−1)/2 for random point sets and for the sets S_f arising from functions. The paper constructs S_f in the prose on p. 2. Definition 1.1 defines the function index v₀(f), and Theorem 1.5 identifies it with the projective index u₀(S_f).

Here K is a family of finite fields indexed by I. The hypothesis says their orders tend to infinity along the filter l. Every prime power occurs as a finite field order. The means in the displayed limits are cast from the rationals to the reals.

For sampling without replacement, express the subset-count ratio as the product of (q²−i)/(q²+q+1−i) for i from 0 to q. Each factor lies between 1−1/(q−1) and 1−1/(q+1). The two resulting powers tend to exp(−1), as does the function avoidance factor (1−1/q)^q. The normalized counts of eligible lines both tend to 2.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.exactMeans`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.functionMean`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.openProblem3`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HKPOpenProblem3.pointMean`
- Dependency: [D5/S3/Geometry/FiniteGeometry/CrupiFicarra52](CrupiFicarra52.md)
