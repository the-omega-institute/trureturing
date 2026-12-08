# The minimum depth of open integrable circuits

## Abstract

For the open-boundary integrable quantum circuits of Garcia Fernandez, Paletta and Retore, the least depth over the configurations with kappa of the N sites carrying -kappa is floor(N/(kappa + 1)) + 1 whenever 1 <= kappa and 2 kappa <= N. The depth of each fixed placement is one plus its longest constant-sign edge run, the minimum for all feasible cardinalities is floor(N/(min(kappa,N-kappa)+1))+1, and the optimum is unique exactly when min(kappa,N-kappa)+1 divides N+1.

**Theorem 1.1 (Minimum depth).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; (1 \le kappa \land 2 \cdot kappa \le N) \Rightarrow (\operatorname{minDepth}\left(N, kappa\right) = \left\lfloor\frac{N}{kappa + 1}\right\rfloor + 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

Read the circuit of a set S of sites as the path of sites 0, 1, ..., N, with site 0 for the boundary gate K1, site N for KN and site k in between for U_k: the circuit lists these gates in the order of the sites outside S decreasing, then 0, then the sites of S increasing, and two gates share a site of the chain exactly when their sites are consecutive. So the circuit fits in L layers exactly when some labelling of the sites 0, ..., N by numbers below L increases along each step from k to k + 1 with k + 1 in S and decreases along each other step. Along a run of consecutive steps outside S the labels decrease, and each of the |S| steps into S can raise the label by at most L - 1, which forces N < (|S| + 1) L; hence the depth is at least floor(N/(kappa + 1)) + 1. Conversely, cutting the sites 1, ..., N into kappa + 1 runs of length at most floor(N/(kappa + 1)) separated by the kappa sites of S gives a labelling below floor(N/(kappa + 1)) + 1, by induction on kappa.

**Theorem 1.2 (Exact precedence bridge).**

$$\forall N \in \mathbb{N},\; \forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \forall L \in \mathbb{N},\; (1 \le N) \Rightarrow (\operatorname{RunsIn}\left(N, \operatorname{circuit}\left(N, S\right), L\right) \Leftrightarrow \operatorname{PathLayers}\left(N, S, L\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.runsIn_iff_pathLayers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

For positive N, index the spatial gate positions by the path vertices 0 through N. The gate list fits in L layers exactly when there is a labeling of these vertices with values below L that increases across each edge j in S and decreases across each edge j outside S. The gate list uses only membership on 1 through N, so the equivalence allows elements of S outside the chain.

**Theorem 1.3 (Constant-sign interval cap).**

$$\forall N \in \mathbb{N},\; \forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \forall L \in \mathbb{N},\; \operatorname{RunsIn}\left(N, \operatorname{circuit}\left(N, S\right), L\right) \Leftrightarrow \operatorname{RunCap}\left(N, S, L\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.runsIn_iff_runCap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

RunCap(N,S,L) requires b-a < L for every interval 0 <= a <= b <= N on which all edges j with a < j <= b belong to S or all are outside S. A constant-sign interval gives an ordered chain of b-a+1 gates. For the converse, at vertex i assign the maximum of the length of the marked suffix ending at i and the length of the unmarked prefix starting at i. These values obey the required strict inequalities and remain below L. At N=0, the actual two boundary gates act on distinct nominal sites and both fit in layer zero. The empty interval requires L > 0.

**Theorem 1.4 (Exact individual depth).**

$$\forall N \in \mathbb{N},\; \forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \forall L \in \mathbb{N},\; \operatorname{depth}\left(N, \operatorname{circuit}\left(N, S\right)\right) \le L \Leftrightarrow \operatorname{RunCap}\left(N, S, L\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.depth_le_iff_runCap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

The depth is attained, since the original sequential list always admits a schedule. Hence depth <= L is equivalent to RunCap(N,S,L), which gives exactly one plus the longest constant-sign run measured in edges, including depth one at N=0.

**Theorem 1.5 (Complement symmetry).**

$$\forall N \in \mathbb{N},\; \forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{depth}\left(N, \operatorname{circuit}\left(N, \operatorname{Complement}\left(N, S\right)\right)\right) = \operatorname{depth}\left(N, \operatorname{circuit}\left(N, S\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.depth_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

Complementing membership on the chain interchanges the signs of all edges and preserves the constant-sign intervals, so the actual circuit depth is unchanged.

**Theorem 1.6 (Minimum for all cardinalities).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; (kappa \le N) \Rightarrow (\operatorname{minDepth}\left(N, kappa\right) = \left\lfloor\frac{N}{\operatorname{min}\left(kappa, N - kappa\right) + 1}\right\rfloor + 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.minDepth_all` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

For kappa <= N, complementing the marked sites exchanges kappa and N-kappa. Apply the restricted minimum theorem to the smaller positive cardinality. When that cardinality is zero, the entire chain is a single constant-sign run of N edges.

**Theorem 1.7 (Unique optimum criterion).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; (kappa \le N) \Rightarrow (\left(\exists S \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{OptimalPlacement}\left(N, kappa, S\right) \land \left(\forall T \in \operatorname{Finset}\left(\mathbb{N}\right),\; (\operatorname{OptimalPlacement}\left(N, kappa, T\right)) \Rightarrow (T = S)\right)\right) \Leftrightarrow \operatorname{min}\left(kappa, N - kappa\right) + 1 \mid N + 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.unique_optimizer_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

Put s = min(kappa,N-kappa) and q = floor(N/(s+1)). For the minority marked set, the saturated case N = s(q+1)+q forces equality in the cumulative layer bound at every vertex. Each marked edge then enters layer q, each unmarked edge lowers the layer by one, and the marked sites are exactly the positive multiples of q+1. If there is slack and q >= 2, balanced prefixes can be extended by a last marked edge followed by either q or q-1 unmarked edges. These choices yield distinct maximum marked sites and attain the same cap. If q = 1 with slack, the two sign counts tie, and complementing an optimizer gives a distinct optimizer. Complement exchanges the two cardinalities bijectively, and the zero minority case has a single placement.

**Theorem 1.8 (Explicit unique placement).**

$$\forall N \in \mathbb{N},\; \forall kappa \in \mathbb{N},\; \forall S \in \operatorname{Finset}\left(\mathbb{N}\right),\; (kappa \le N \land \left(\operatorname{OptimalPlacement}\left(N, kappa, S\right) \land \operatorname{min}\left(kappa, N - kappa\right) + 1 \mid N + 1\right)) \Rightarrow (\left((kappa \le N - kappa) \Rightarrow (S = \operatorname{Multiples}\left(N, \left\lfloor\frac{N}{\operatorname{min}\left(kappa, N - kappa\right) + 1}\right\rfloor + 1\right))\right) \land \left((N - kappa < kappa) \Rightarrow (S = \operatorname{Complement}\left(N, \operatorname{Multiples}\left(N, \left\lfloor\frac{N}{\operatorname{min}\left(kappa, N - kappa\right) + 1}\right\rfloor + 1\right)\right))\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.optimizer_eq_of_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miguel Garcia Fernandez, Chiara Paletta, Ana L. Retore (2026). *Open-boundary integrable quantum circuits with different geometries*. DOI: [10.48550/arXiv.2607.02093](https://doi.org/10.48550/arXiv.2607.02093). URL: <https://arxiv.org/abs/2607.02093v1>.

*Commentary.*

OptimalPlacement(N,kappa,S) requires S to be a subset of 1 through N, to have cardinality kappa, and to attain minDepth(N,kappa). If s+1 divides N+1, let P be the set of positive multiples of q+1 within the chain. The unique placement is P when kappa <= N-kappa, and the chain complement of P otherwise. At N = 8 and kappa = 2 it is {3,6} of depth 3; at N = 11 and kappa = 2 it is {4,8} of depth 4. At N = 11 the clustered placement {2,3} has a longest unmarked run of 8 edges and depth 9.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.depth_complement`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.depth_le_iff_runCap`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.minDepth_all`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.optimizer_eq_of_dvd`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.result`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.runsIn_iff_pathLayers`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.runsIn_iff_runCap`
- Truth anchor: `D5/S3/Quantum/Dynamics/OpenIntegrableCircuitMinDepth.unique_optimizer_iff`
- Dependency: [D5/S3/Quantum/Dynamics/OpenIntegrableCircuitDepthRefutation](OpenIntegrableCircuitDepthRefutation.md)
