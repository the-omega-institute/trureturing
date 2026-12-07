# The Rado graph as the whole inseparability graph

## Abstract

A second-countable T1 topology on the naturals has exactly the binary Rado graph as its inseparability graph.

**Definition 1.1 (The binary Rado graph).**

$$\forall x \in Nat,\; \forall y \in Nat,\; binaryRado.Adj x y \Leftrightarrow (x < y \land y.testBit x = true) \lor (y < x \land x.testBit y = true)$$

*Formalization.* `D5/S3/Topology/Separation/CameronVinodKumar.binaryRado` (`✓ std3`).

*Citation.* Peter J. Cameron (2013). *The random graph*. URL: <https://arxiv.org/abs/1301.7544>.

*Commentary.*

The vertex type is Nat. For two distinct vertices the larger vertex is adjacent to the smaller exactly when the bit of the larger indexed by the smaller is set. The strict inequalities make adjacency irreflexive. Swapping the vertices interchanges the two disjuncts.

**Definition 1.2 (The inseparability graph of a topology).**

$$\forall u \in UniverseLevel,\; \forall X \in Type_{u},\; \forall t \in TopologicalSpace\left(X\right),\; \forall x \in X,\; \forall y \in X,\; (inseparabilityGraph\left(t\right)).Adj x y \Leftrightarrow x \neq y \land (\forall U \in Set\left(X\right),\; U \in \operatorname{nhds} t x \Rightarrow \left(\forall V \in Set\left(X\right),\; V \in \operatorname{nhds} t y \Rightarrow \operatorname{Set.Nonempty}\left(\operatorname{Set.inter}\left(U, V\right)\right)\right))$$

*Formalization.* `D5/S3/Topology/Separation/CameronVinodKumar.inseparabilityGraph` (`✓ std3`).

*Citation.* Peter J. Cameron and Vinod Kumar P. B. (2026). *Graphs on topological spaces*. DOI: [10.48550/arXiv.2610.14783](https://doi.org/10.48550/arXiv.2610.14783). URL: <https://arxiv.org/html/2610.14783v1>.

*Commentary.*

For any carrier X in Type u and topology t on X, the vertices are all of X. Distinct vertices are adjacent when every set in the neighborhood filter of the first meets every set in the neighborhood filter of the second. Each neighborhood contains an open neighborhood of its point, so the same criterion results from using only open neighborhoods. This is the graph of Definition 3.1(ii).

**Theorem 1.3 (An exact realization on the natural numbers).**

$$\exists t \in TopologicalSpace\left(Nat\right),\; T1Space\left(t\right) \land \left(SecondCountableTopology\left(t\right) \land \left((inseparabilityGraph\left(t\right)) = binaryRado \land \left(Nonempty\left((\operatorname{SimpleGraph.Iso}\left((inseparabilityGraph\left(t\right)), binaryRado\right))\right) \land (\forall P \in Finset\left(Nat\right),\; \forall Q \in Finset\left(Nat\right),\; Disjoint\left(P, Q\right) \Rightarrow \left(\exists z \in Nat,\; \neg (z \in (P \cup Q)) \land \left((\forall a \in Nat,\; a \in P \Rightarrow (inseparabilityGraph\left(t\right)).Adj a z) \land (\forall b \in Nat,\; b \in Q \Rightarrow \neg ((inseparabilityGraph\left(t\right)).Adj b z))\right)\right))\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Separation/CameronVinodKumar.remark_10_9` (`✓ std3`). ∎

*Resolves.* `Problems/cameron-vinod-kumar-remark-10-9` (proved) by `D5/S3/Topology/Separation/CameronVinodKumar.remark_10_9`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cameron-vinod-kumar-remark-10-9","declaration_gid":"D5/S3/Topology/Separation/CameronVinodKumar.remark_10_9","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peter J. Cameron and Vinod Kumar P. B. (2026). *Graphs on topological spaces*. DOI: [10.48550/arXiv.2610.14783](https://doi.org/10.48550/arXiv.2610.14783). URL: <https://arxiv.org/html/2610.14783v1>.

*Commentary.*

Remark 10.9 asks whether a countable space can have the Rado graph as its whole inseparability graph. The topology here is T1 and second countable on Nat. Its inseparability graph is equal to binaryRado on that carrier, so the identity on Nat gives a graph isomorphism. For every disjoint finite pair P and Q, a vertex outside their union is adjacent to every member of P and to no member of Q. Empty finite sets are included.

To realize a finite disjoint set of required one bits and zero bits, add a fresh one bit above every prescribed index and above the desired bound. The sum of the corresponding distinct powers of two has exactly these one bits. Applying this to P and Q produces a vertex larger than every vertex in either set and gives the graph extension property.

For each nonedge x < y, assign the pair a distinct natural coordinate by Nat.pair. The two subbasic sides contain x and y respectively, together with vertices of the form 2 to the power 2n+1 for which 2n+1 exceeds y. The bit of n at the pair's coordinate chooses the side. The sequence is independent because its vertices are even and their sole set bits have odd indices. A sequence vertex admitted to either side lies above both endpoints and has no edge to either. The opposite sides are therefore disjoint and have no cross edges.

Use both sides of each nonedge and every singleton complement as the subbasis. If two vertices are adjacent, finite subbasic neighborhoods around them cannot impose opposite bits at a shared coordinate. Such an opposite pair of sides would either share a point or have a cross edge. A sufficiently large n realizing the combined bits gives a sequence vertex in both neighborhoods and avoids every singleton deleted by the finite selection. Arbitrary open neighborhoods contain such finite intersections. Nonedges already have disjoint subbasic neighborhoods. Singleton complements give T1, and the countable subbasis gives second countability.

## References

- Truth anchor: `D5/S3/Topology/Separation/CameronVinodKumar.binaryRado`
- Truth anchor: `D5/S3/Topology/Separation/CameronVinodKumar.inseparabilityGraph`
- Truth anchor: `D5/S3/Topology/Separation/CameronVinodKumar.remark_10_9`
