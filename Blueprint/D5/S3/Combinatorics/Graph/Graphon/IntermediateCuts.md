# Intermediate connected cut sides

## Abstract

After integrating out the outside types, the outside-neighbor count has a binomial law.

Let ν be a probability measure on a measurable type space and W a measurable unit-interval kernel. Define g by the closed integral-degree sublevel sets and let L be the Laplace transform of the integral degree. The finite sum runs over the selected sizes S. The bound applies to its displayed majorant of the intermediate cut contributions.

**Theorem 1.1 (Intermediate connected cut sides).**

$$\begin{aligned}g(t)=o(t) (t\to0^{+}) \implies \exists \gamma \in (0,1/2],\\\forall n,r,m \in \mathbb{N}, \forall S \subseteq \mathbb{N} finite, (\forall j \in S, 0 < j \land m \le j \land j \le \gamma n)\\\implies \sum_{j \in S} 2^r C(n,j) L(n/(8j))^j \le 2^r (1/2)^m/(1-1/2).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/IntermediateCuts.intermediate_cut_geometric_sum_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After integrating out the outside types, the outside-neighbor count has a binomial law. Combining its lower-tail moment estimate with the degree Laplace bound yields a geometric majorant over intermediate side sizes.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/IntermediateCuts.intermediate_cut_geometric_sum_bound`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/DegreeFirstMoment](DegreeFirstMoment.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/PairArrivals](PairArrivals.md)
