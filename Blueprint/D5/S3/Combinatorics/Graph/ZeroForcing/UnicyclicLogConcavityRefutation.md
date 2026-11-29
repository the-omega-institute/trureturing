# Connected zero forcing on a unicyclic graph

## Abstract

The connected zero forcing polynomial can fail log-concavity on a graph with one cycle.

**Definition 1.1 (Log-concavity for every unicyclic graph).**

$$\forall (V : Type), [\operatorname{Fintype}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \operatorname{unicyclic}\left(G\right) \Rightarrow (\forall (i : \mathbb{N}), \operatorname{coefficient}\left(G, i\right) \cdot \operatorname{coefficient}\left(G, (i + 2)\right) \le \operatorname{coefficient}\left(G, (i + 1)\right)^{2})$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.claim` (`✓ std3`).

*Citation.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. URL: <https://arxiv.org/html/2611.10985v2#S6.Thmtheorem2>.

*Commentary.*

Problem 6.2 of Mukherjee and Ray, arXiv:2611.10985v2, asks whether the connected zero forcing polynomial of a unicyclic graph is always log-concave. Unicyclic means connected and admitting a simple cycle whose undirected edge set equals that of every simple cycle of the graph. The equality identifies rotations and reversals. The coefficient counts initial vertex subsets of the specified size that induce a connected graph and force the entire graph under ordinary zero forcing. The index i represents the center degree i + 1.

**Theorem 1.2 (A six-cycle with three leaves gives a counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. URL: <https://arxiv.org/html/2611.10985v2#S6.Thmtheorem2>.

*Commentary.*

Use the cycle 0, 1, 2, 3, 4, 5, 0 and leaves 6 and 7 at vertex 0 and leaf 8 at vertex 3. Every vertex connects to the cycle. Every simple cycle has the same six undirected edges because a leaf cannot lie on a cycle and the remaining graph is exactly the six-cycle.

The seven minimal forts are {6,7}, {1,2,4,5}, {1,2,6,8}, {1,2,7,8}, {1,3,5,8}, {4,5,6,8}, and {4,5,7,8}. A fort is a nonempty set in which each outside vertex has zero or at least two neighbors. No legal force can enter a disjoint fort. When the forcing closure is proper, its complement is a disjoint fort by ContingentThreshold.closure_complement_fort. Checking the seven forts and the induced connectivity of the starting subsets gives coefficients 4, 7, and 18 at degrees 4, 5, and 6. At degree 5 the required inequality fails because 49 is less than 72.

This resolves the second sentence of Problem 6.2. The general coefficient formula and the fixed-order, fixed-leaf-count extrema are separate questions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/UnicyclicLogConcavityRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ConnectedForcingCrossingRefutation](ConnectedForcingCrossingRefutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ContingentThreshold](ContingentThreshold.md)
