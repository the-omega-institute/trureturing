# The degree-four radius-two boundary for radial Moore graphs

## Abstract

A central vertex and at most one distant vertex per row are incompatible at Moore order seventeen and degree four.

**Definition 1.1 (The degree-four boundary class).**

$$\exists (V : Type) [\operatorname{Fintype} V] (G : \operatorname{SimpleGraph} V) [\operatorname{DecidableRel} G.Adj] (r : V),
\lvert V \rvert = 17 \land G.IsRegularOfDegree 4 \land G.Connected \land
(\forall y, G.dist(r, y) \leq 2) \land
(\forall x y z, 2 < G.dist(x, y) \Rightarrow 2 < G.dist(x, z) \Rightarrow y = z)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nacho López, Josep M. Miret, Jordi Pujolàs, James Tuite (2026). *Graphs with repeats and outliers*. URL: <https://arxiv.org/abs/2612.26511v1>.

*Commentary.*

The root is within distance two of every vertex. For each vertex, two vertices beyond distance two from it must coincide. The type of vertices is finite and graph adjacency is decidable.

**Theorem 1.2 (Nonexistence at degree four).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Nacho López, Josep M. Miret, Jordi Pujolàs, James Tuite (2026). *Graphs with repeats and outliers*. URL: <https://arxiv.org/abs/2612.26511v1>.

*Commentary.*

At a root within distance two of every vertex, the four neighbors head four disjoint triples. The off-diagonal short-walk counts in each row sum to sixteen. A row with an outlier has precisely one doubled entry. The exceptional branch margins form disjoint directed cycles, giving five cases up to relabeling.

The six cross-triple Boolean blocks are enumerated by their row and column margins. The split certificates exhaust the block choices. Every terminal branch either has an empty block choice or forces short-walk multiplicities outside the permitted row bounds.

Definition 2.1 of López, Miret, Pujolàs and Tuite gives the unique-outlier condition at each noncentral vertex. Central vertices have no outlier and supply the root. At degree four and radius two the Moore order is seventeen, so the class in Definition 2.1 is empty in these parameters. Any counterexample to Problem 4.1 must have other parameters.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.result`
