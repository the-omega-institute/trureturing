# Graphon first moment for low-degree vertices

## Abstract

Conditional on the type of one vertex, its incident statuses give an exact binomial degree distribution.

Let μ be a probability measure on a measurable type space and let W be a measurable symmetric kernel with values in the unit interval. The function g is the μ-mass of the types with integral degree at most t. Expectation is over independent μ-types and the fixed-type pair-status law at cut q on n+1 vertices. The count N includes vertices of degree at most the fixed natural threshold r.

**Theorem 1.1 (Graphon first moment for low-degree vertices).**

$$\begin{aligned}0 < q \le 1, g(t)=o(t) (t\to0^{+}), r \in \mathbb{N}\\\implies \lim_{n\to\infty} E[N_r(n+1,q)]=0.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/DegreeFirstMoment.tendsto_averagedLowMean` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Conditional on the type of one vertex, its incident statuses give an exact binomial degree distribution. Bounding the binomial lower tail by the degree Laplace envelope yields decay of the expected low-degree count.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/DegreeFirstMoment.tendsto_averagedLowMean`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/PairArrivals](PairArrivals.md)
