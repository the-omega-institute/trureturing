# From the common window to the hitting event

## Abstract

The early, intermediate, and macroscopic failure probabilities are combined on the common probability space.

Fix a connected symmetric Borel-measurable graphon W on the unit interval I, with degree tail g. For each n take a probability space of outcomes with law μₙ. A measurable sample map gives the n vertex types and the pair statuses on one outcome. The early and late graphs use cuts one and two of those same statuses. The early selector pₙ is a measurable function of the type vector x in Iⁿ alone. The late cut qₙ is fixed at each n, and 0 ≤ pₙ(x) ≤ qₙ ≤ 1 for every x. Jointₙ requires the sample map to preserve measure from μₙ to the joint window law Jₙ, which samples independent uniform types and uses the fixed-type pair law at pₙ(x) and qₙ.

For each outcome ω, the rank-indexed graphs Gₙ(ω,i) are increasing under graph inclusion for all natural ranks i. The natural ranks earlyRankₙ(ω), lateRankₙ(ω) and lastₙ(ω) are specified for that outcome. Rankₙ means that for μₙ-almost every ω, earlyRankₙ(ω) ≤ lateRankₙ(ω) ≤ lastₙ(ω), and the graphs at those first two ranks equal the early and late window graphs, respectively.

Couplingₙ requires the host-priority sample map from the same outcome space to be measure-preserving from μₙ to the product of the W-random host status law and the independent pair-retention law at log(n)/(2n), with cut zero at n = 0. Read the host graph from the first coordinate and keep its edges whose priority indicators are retained in the second coordinate. Thus, conditional on the host, the thinning uses independent retention marks. The thinned host must be a subgraph of the early window graph for μₙ-almost every outcome.

Write Lₙ(x,s) for the fixed-type expected count of vertices of degree at most r at cut s. The event Bₙ requires Lₙ(x,qₙ) ≤ hₙ and the degree window. The early low-degree set must have size strictly between zero and n−r, the late low-degree set must be empty, and no new edge may join two early low-degree vertices. Write Ptypes,n for the law of n independent uniform types.

For each outcome, the degree hitting set consists of natural ranks i ≤ lastₙ(ω) at which every vertex has degree at least r+1. The connectivity hitting set consists of natural ranks i ≤ lastₙ(ω) at which deleting any set of at most r vertices leaves a connected induced graph. The event Fₙ requires an index that is the least element of both hitting sets.

**Theorem 1.1 (From the common window to the hitting event).**

$$\begin{aligned}g(t)=o(t) (t\to0^{+}), r \in \mathbb{N}, \forall n, Joint_n \land q_n>0,\\q_n\to0, h_n\to\infty, q_n h_n^2\to0,\\(\forall x, L_n(x,q_n) \le h_n \implies L_n(x,p_n(x)) \le h_n) \quad eventually,\\P_{types,n}(h_n < L_n(x,q_n))\to0, J_n(B_n)\to1,\\Rank_n \land Coupling_n \quad eventually\\\implies \lim_{n\to\infty} \mu_n(F_n)=1.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/HittingWindow.graphon_coincidentHits_tendsto_one_of_common_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The early, intermediate, and macroscopic failure probabilities are combined on the common probability space. Each nonexceptional sample supplies a finite prefix that is the first hit for both properties.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/HittingWindow.graphon_coincidentHits_tendsto_one_of_common_law`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/DegreeWindow](DegreeWindow.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/IntermediateCuts](IntermediateCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/MacroscopicCuts](MacroscopicCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/SampledHostCuts](SampledHostCuts.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/SmallCuts](SmallCuts.md)
