# Repair spread in cyclic quartic graphs

## Abstract

The repair spread of perfect codes is unbounded even among connected fully edge-repairable quartic graphs.

**Definition 1.1 (Vertex type).**

$$\forall (k : \mathbb{N}), \operatorname{Vertex}\left(k\right) = \operatorname{Sum}\left(\operatorname{Prod}\left(\operatorname{Fin}\left(k\right), \operatorname{Fin}\left(3\right)\right), \operatorname{Sum}\left(\operatorname{Fin}\left(k\right), \operatorname{Fin}\left(k\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the left summand, a(i,t) denotes vertex t of triangle i. The two right summands consist of the vertices b(i) and c(i).

**Definition 1.2 (Cyclic graph).**

$$\forall (k : \mathbb{N}), \forall (u : \operatorname{Vertex}\left(k\right)), \forall (v : \operatorname{Vertex}\left(k\right)), (\operatorname{Adj}\left(\operatorname{cyclic}\left(k\right), u, v\right)) \Leftrightarrow (\exists (i : \operatorname{Fin}\left(k\right)), (\exists (t : \operatorname{Fin}\left(3\right)), \exists (w : \operatorname{Fin}\left(3\right)), (\neg t = w) \land (\{u, v\} = \{\operatorname{a}\left(i, t\right), \operatorname{a}\left(i, w\right)\})) \lor ((\exists (t : \operatorname{Fin}\left(3\right)), (\{u, v\} = \{\operatorname{a}\left(i, t\right), \operatorname{b}\left(i\right)\}) \lor (\{u, v\} = \{\operatorname{a}\left(\operatorname{s}\left(i\right), t\right), \operatorname{c}\left(i\right)\})) \lor (\{u, v\} = \{\operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\})))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cyclic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The undirected edges are the pairs in the display. The index permutation s is the cyclic successor finRotate on Fin k.

**Definition 1.3 (Decidable adjacency).**

$$\forall (k : \mathbb{N}), \operatorname{DecidableRel}\left(\operatorname{Adj}\left(\operatorname{cyclic}\left(k\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cyclicDecidableAdj` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Compare the endpoint tags and their finite coordinates.

**Definition 1.4 (Triangle transversal).**

$$\forall (k : \mathbb{N}), \forall (f : \operatorname{Fin}\left(k\right) \to \operatorname{Fin}\left(3\right)), \operatorname{transversal}\left(f\right) = \{y : \operatorname{Vertex}\left(k\right) \mid \exists (i : \operatorname{Fin}\left(k\right)), y = \operatorname{a}\left(i, \operatorname{f}\left(i\right)\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.transversal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

One vertex is selected from each triangle by the function f.

**Definition 1.5 (First bridge code).**

$$\forall (k : \mathbb{N}), \operatorname{bCode}\left(k\right) = \{y : \operatorname{Vertex}\left(k\right) \mid \exists (i : \operatorname{Fin}\left(k\right)), y = \operatorname{b}\left(i\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.bCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Select the first endpoint of each bridge edge.

**Definition 1.6 (Second bridge code).**

$$\forall (k : \mathbb{N}), \operatorname{cCode}\left(k\right) = \{y : \operatorname{Vertex}\left(k\right) \mid \exists (i : \operatorname{Fin}\left(k\right)), y = \operatorname{c}\left(i\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cCode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Select the second endpoint of each bridge edge.

**Definition 1.7 (Single-edge deletion).**

$$\forall (V : Type), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (u : V), \forall (v : V), \forall (x : V), \forall (y : V), (\operatorname{Adj}\left(\operatorname{deleteEdge}\left(G, u, v\right), x, y\right)) \Leftrightarrow ((\operatorname{Adj}\left(G, x, y\right)) \land (\neg \{x, y\} = \{u, v\}))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.deleteEdge` (`✓ std3`).

*Citation.* Leonard M. Paleta (2026). *Maximum Edge Repair Costs of Perfect Codes in Graphs*. DOI: [10.48550/arXiv.2611.41121](https://doi.org/10.48550/arXiv.2611.41121). URL: <https://arxiv.org/pdf/2611.41121v1#page=19>.

*Commentary.*

Delete the unordered pair of endpoints from the edge set and retain the vertex type.

**Definition 1.8 (Full edge repairability).**

$$\forall (V : Type), \forall (G : \operatorname{SimpleGraph}\left(V\right)), (\operatorname{FullyRepairable}\left(G\right)) \Leftrightarrow (\forall (u : V), \forall (v : V), (\operatorname{Adj}\left(G, u, v\right)) \Rightarrow (\exists (D : \operatorname{Finset}\left(V\right)), \operatorname{IsPerfectCode}\left(\operatorname{deleteEdge}\left(G, u, v\right), D\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.FullyRepairable` (`✓ std3`).

*Citation.* Leonard M. Paleta (2026). *Maximum Edge Repair Costs of Perfect Codes in Graphs*. DOI: [10.48550/arXiv.2611.41121](https://doi.org/10.48550/arXiv.2611.41121). URL: <https://arxiv.org/pdf/2611.41121v1#page=19>.

*Commentary.*

Every edge admits a surviving code. The existing IsPerfectCode predicate means that each closed neighborhood has exactly one member of the code.

**Definition 1.9 (Finite single-edge cost).**

$$\forall (V : Type), [\operatorname{DecidableEq}\left(V\right)] \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (C : \operatorname{Finset}\left(V\right)), \forall (u : V), \forall (v : V), \forall (r : \mathbb{N}), (\operatorname{RepairCost}\left(G, C, u, v, r\right)) \Leftrightarrow (\operatorname{IsLeast}\left(\{n : \mathbb{N} \mid \exists (D : \operatorname{Finset}\left(V\right)), (\operatorname{IsPerfectCode}\left(\operatorname{deleteEdge}\left(G, u, v\right), D\right)) \land (\operatorname{card}\left(C \Delta D\right) = n)\}, r\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.RepairCost` (`✓ std3`).

*Citation.* Leonard M. Paleta (2026). *Maximum Edge Repair Costs of Perfect Codes in Graphs*. DOI: [10.48550/arXiv.2611.41121](https://doi.org/10.48550/arXiv.2611.41121). URL: <https://arxiv.org/pdf/2611.41121v1#page=19>.

*Commentary.*

The cost is attained and is least among the symmetric-difference sizes. If there is no repair, the paper assigns infinity and this predicate has no natural-number witness.

**Definition 1.10 (Worst cost of one code).**

$$\forall (V : Type), [\operatorname{DecidableEq}\left(V\right)] \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (C : \operatorname{Finset}\left(V\right)), \forall (r : \mathbb{N}), (\operatorname{CodeWorst}\left(G, C, r\right)) \Leftrightarrow (\operatorname{IsGreatest}\left(\{n : \mathbb{N} \mid \exists (u : V), \exists (v : V), (\operatorname{Adj}\left(G, u, v\right)) \land (\operatorname{RepairCost}\left(G, C, u, v, n\right))\}, r\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.CodeWorst` (`✓ std3`).

*Citation.* Leonard M. Paleta (2026). *Maximum Edge Repair Costs of Perfect Codes in Graphs*. DOI: [10.48550/arXiv.2611.41121](https://doi.org/10.48550/arXiv.2611.41121). URL: <https://arxiv.org/pdf/2611.41121v1#page=19>.

*Commentary.*

For graphs with an edge and full repairability, this is the maximum over all edges. Either ordering of the endpoints describes the same deletion.

**Definition 1.11 (Extrema over the initial codes).**

$$\forall (V : Type), [\operatorname{DecidableEq}\left(V\right)] \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (l : \mathbb{N}), \forall (h : \mathbb{N}), (\operatorname{RepairExtrema}\left(G, l, h\right)) \Leftrightarrow ((\operatorname{IsLeast}\left(\{n : \mathbb{N} \mid \exists (C : \operatorname{Finset}\left(V\right)), (\operatorname{IsPerfectCode}\left(G, C\right)) \land (\operatorname{CodeWorst}\left(G, C, n\right))\}, l\right)) \land (\operatorname{IsGreatest}\left(\{n : \mathbb{N} \mid \exists (C : \operatorname{Finset}\left(V\right)), (\operatorname{IsPerfectCode}\left(G, C\right)) \land (\operatorname{CodeWorst}\left(G, C, n\right))\}, h\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.RepairExtrema` (`✓ std3`).

*Citation.* Leonard M. Paleta (2026). *Maximum Edge Repair Costs of Perfect Codes in Graphs*. DOI: [10.48550/arXiv.2611.41121](https://doi.org/10.48550/arXiv.2611.41121). URL: <https://arxiv.org/pdf/2611.41121v1#page=19>.

*Commentary.*

The lowest and highest attained worst costs range over all initial perfect codes. Finite vertex sets are represented by finsets.

**Theorem 1.12 (Exact classification and extrema).**

$$\forall (k : \mathbb{N}), (0 < k) \Rightarrow ((\operatorname{card}\left(\operatorname{Vertex}\left(k\right)\right) = 5 \cdot k) \land ((\operatorname{Connected}\left(\operatorname{cyclic}\left(k\right)\right)) \land ((\forall (u : \operatorname{Vertex}\left(k\right)), \operatorname{degree}\left(\operatorname{cyclic}\left(k\right), u\right) = 4) \land ((\forall (C : \operatorname{Finset}\left(\operatorname{Vertex}\left(k\right)\right)), (\operatorname{IsPerfectCode}\left(\operatorname{cyclic}\left(k\right), C\right)) \Leftrightarrow ((C = \operatorname{bCode}\left(k\right)) \lor ((C = \operatorname{cCode}\left(k\right)) \lor (\exists (f : \operatorname{Fin}\left(k\right) \to \operatorname{Fin}\left(3\right)), C = \operatorname{transversal}\left(f\right))))) \land ((\operatorname{FullyRepairable}\left(\operatorname{cyclic}\left(k\right)\right)) \land (\operatorname{RepairExtrema}\left(\operatorname{cyclic}\left(k\right), 2, 2 \cdot k\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cyclic_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Leonard M. Paleta (2026). *Maximum Edge Repair Costs of Perfect Codes in Graphs*. DOI: [10.48550/arXiv.2611.41121](https://doi.org/10.48550/arXiv.2611.41121). URL: <https://arxiv.org/pdf/2611.41121v1#page=19>.

*Commentary.*

Every closed neighborhood contains a triangle and two bridge vertices, so the degree is four. The bridge edges join successive triangles. The three neighborhood equations make the numbers selected from the three vertex types constant around the cycle, and their sum is one. Theorem 42 gives the deletion criterion in degree four. In the count of closed neighborhoods centered at a surviving code, each deleted-edge endpoint in the code contributes a loss of one. The loss is divisible by five and at most two, so it vanishes. A transversal changes at most one representative to avoid the failed edge, with cost two when an endpoint was selected. Every surviving repair of a bridge code that meets the edge is disjoint from the initial code, with cost twice k. These two worst costs attain the limits of Corollary 43.

**Theorem 1.13 (Unbounded repair spread).**

$$\forall (M : \mathbb{N}), \exists (V : Type), [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] \exists (G : \operatorname{SimpleGraph}\left(V\right)), \exists (l : \mathbb{N}), \exists (h : \mathbb{N}), (\operatorname{Connected}\left(G\right)) \land ((\exists (u : V), \exists (v : V), \operatorname{Adj}\left(G, u, v\right)) \land ((\exists (C : \operatorname{Finset}\left(V\right)), \operatorname{IsPerfectCode}\left(G, C\right)) \land ((\operatorname{FullyRepairable}\left(G\right)) \land ((\operatorname{RepairExtrema}\left(G, l, h\right)) \land (M < h - l)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.repair_spread_unbounded` (`✓ std3`). ∎

*Resolves.* `Problems/paleta-2026-problem-57-unbounded-repair-spread` (proved) by `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.repair_spread_unbounded`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"paleta-2026-problem-57-unbounded-repair-spread","declaration_gid":"D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.repair_spread_unbounded","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Leonard M. Paleta (2026). *Maximum Edge Repair Costs of Perfect Codes in Graphs*. DOI: [10.48550/arXiv.2611.41121](https://doi.org/10.48550/arXiv.2611.41121). URL: <https://arxiv.org/pdf/2611.41121v1#page=19>.

*Commentary.*

Problem 57, printed page 19. Characterize the connected graphs with R_min(Γ) = R_max(Γ) < ∞, and determine whether σ_R(Γ) is unbounded among connected fully edge-repairable graphs. The displayed statement answers the unboundedness clause. Here V is finite, G is simple and connected with an edge, and C is an initial perfect code. The extrema and their difference are natural numbers because full edge repairability makes every cost finite. Take k equal to M plus two and use the bridge edge at index zero to witness an edge. The equal-extrema characterization remains open in this settlement.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.CodeWorst`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.FullyRepairable`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.RepairCost`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.RepairExtrema`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.bCode`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cCode`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cyclic`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cyclicDecidableAdj`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.cyclic_family`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.deleteEdge`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.repair_spread_unbounded`
- Truth anchor: `D5/S3/Combinatorics/Graph/Domination/PaletaRepairSpread.transversal`
- Dependency: [D5/S3/Combinatorics/CayleySumCodes/PerfectCodeTransversal](../../CayleySumCodes/PerfectCodeTransversal.md)
