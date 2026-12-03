# Connected induced sets in unicyclic graphs

## Abstract

An exact finite search gives the smallest connected induced set count and all minimizing unicyclic graphs at fixed order and cut count.

**Theorem 1.1 (Exact minimum and all equality cases).**

$$\forall (V : Type), [\operatorname{Finite}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (n : \mathbb{N}), \forall (c : \mathbb{N}), \operatorname{InClass}\left(G, n, c\right)\implies (\operatorname{familyMinimumScore}\left(c, (n-c)\right) \le \operatorname{connectedSetCount}\left(G\right) \land (\operatorname{connectedSetCount}\left(G\right)=\operatorname{familyMinimumScore}\left(c, (n-c)\right)\iff \operatorname{EqualityCase}\left(G, n, c\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri; Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

The class requires connectedness, equal edge and vertex counts, order n and exactly c vertices whose deletion disconnects the graph. It is nonempty exactly when n is at least c + 3. A graph attains the computed count in each feasible class. The objective counts nonempty vertex subsets inducing a connected graph. Strict bridge reattachments force every minimizing rooted attachment to have its cut vertices on a path. Strict concavity in two positive path lengths then leaves at most one off-cycle cut path. Enumerating its feasible cycle and leaf data gives the least score and every tying code. The equality predicate represents the cycle for c = 0 and every graph isomorphic to a tying code for positive c. Several codes can represent the same graph. For c = 0 the count is n(n − 1) + 1.

**Theorem 1.2 (Closed formula with five non-cut vertices).**

$$\forall (V : Type), [\operatorname{Finite}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (c : \mathbb{N}), \operatorname{InClass}\left(G, (5+c), c\right)\implies 5\leq c\implies (\operatorname{familyMinimumScore}\left(c, ((5+c)-c)\right)=\operatorname{binomial}\left(c, 2\right)+10\cdot c+26 \land (\operatorname{EqualityCase}\left(G, (5+c), c\right)\iff \operatorname{Nonempty}\left(\operatorname{GraphIso}\left(G, \operatorname{squarePatternGraph}\left(c\right)\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.global_five_noncut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ahmed Alghafri; Audace A. V. Dossou-Olory (2026). *Graphs with a given number of cut vertices and the fewest connected induced subgraphs*. DOI: [10.48550/arXiv.2612.00029](https://doi.org/10.48550/arXiv.2612.00029). URL: <https://arxiv.org/abs/2612.00029v1>.

*Commentary.*

For c at least five and n = c + 5, the minimum is the binomial coefficient c choose 2 plus 10c + 26. The only minimizing isomorphism class is the square with a path of c − 1 edges from one cycle vertex to a vertex bearing two leaves.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.global_five_noncut`
- Truth anchor: `D5/S3/Combinatorics/Graph/UnicyclicMinimization/GlobalMinimum.result`
