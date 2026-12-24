# Classification of nonspanning square partitions

## Abstract

The first nonspanning square partitions of unequal finite Cartesian carriers.

**Theorem 1.1 (Exactly five positive blocks in two dimension families).**

$$\forall X \in FiniteType,\; \forall Y \in FiniteType,\; \forall T \in FiniteType,\; \forall n \in Nat,\; ((0 < \operatorname{card}\left(X\right)) \land ((\operatorname{card}\left(X\right) < \operatorname{card}\left(Y\right)) \land (n \le 5))) \Rightarrow ((\exists I \in T \to \operatorname{Finset}\left(X\right),\; \exists J \in T \to \operatorname{Finset}\left(Y\right),\; (\forall t \in T,\; (\operatorname{card}\left(I\left(t\right)\right) = \operatorname{card}\left(J\left(t\right)\right)) \land (\operatorname{card}\left(I\left(t\right)\right) < \operatorname{card}\left(X\right))) \land ((\forall x \in X,\; \forall y \in Y,\; \operatorname{ExistsUnique}\left(t:T, (\operatorname{mem}\left(x, I\left(t\right)\right)) \land (\operatorname{mem}\left(y, J\left(t\right)\right))\right)) \land (\operatorname{card}\left(\operatorname{Active}\left(J\right)\right) = n))) \Leftrightarrow ((n = 5) \land ((5 \le \operatorname{card}\left(T\right)) \land (\exists d \in Nat,\; (0 < d) \land (((\operatorname{card}\left(X\right) = 5 \cdot d) \land (\operatorname{card}\left(Y\right) = 6 \cdot d)) \lor ((\operatorname{card}\left(X\right) = 6 \cdot d) \land (\operatorname{card}\left(Y\right) = 7 \cdot d)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/BridgeGraph/FiveSquareNonspanning.nonspanning_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let X, Y and T be arbitrary finite types. Write a=|X| and b=|Y| and assume 0<a<b. For each natural number n≤5, the statement on the left asks for finite subsets I(t) of X and J(t) of Y, for every t in T. It requires |I(t)|=|J(t)|<a for every t, and every pair (x,y) must belong to exactly one product I(t)×J(t). Exactly n labels have nonempty J(t). The statement on the right requires n=5, at least five available labels in T, and a positive integer d with dimensions (5d,6d) or (6d,7d). Unused labels carry empty subsets.

Discard empty blocks. The incident blocks of each row partition the columns, and the incident blocks of each column partition the rows. A column must meet at least two blocks, since its sole block would span the rows. The row and column incidence sums coincide by equality of the two side sizes of each block. As b>a, some row meets at least three blocks. Each column meets one block through that row and at least one outside it. A sole outside block would cover b columns and require b rows. The budget thus forces three blocks through the chosen row and two outside. The two outside column supports cover Y. An overlap would make their row supports disjoint, giving total column size at most a. Hence the outside column supports partition Y.

If the outside blocks share a row support S, every inside block has row support X minus S. In any column the unique inside and outside blocks there partition X. The column widths give b=2|S|=3(a−|S|), which yields the family (5d,6d). Otherwise take a row in one outside support and outside the other. Its inside blocks cover exactly the other outside column band. The three inside column supports split between the two outside bands, one support in one band and two in the other. In a band of width w refined by k inside supports, each inside block has side a−w because it and the outside block partition the rows in any of its columns. Thus w=k(a−w). The two widths are a/2 and 2a/3, so a is divisible by six and b=7a/6.

For (5d,6d), take consecutive row bands of widths 3d and 2d. Across the first band take two consecutive column intervals of length 3d, and across the second take three of length 2d. For (6d,7d), take column bands of widths 3d and 4d. The first splits into two row intervals of length 3d. The second has a square on the first 4d rows and two side-2d squares on the remaining rows. The half-open coordinate intervals cover each pair once. Bijections transport them to any X and Y of these cardinalities. Every square has positive side strictly below a.

Equal side sizes supply the block bijections for RectangularBlockPartition.unitary_exact_width. Applied to either construction, that result gives a routed unitary of exact width five on the original exchanged carriers. The present classification concerns the existence of these partitions.

Kenyon (arXiv:math/9411215, Theorem 1) studies geometric rectangle tilings by squares. Brooks, Smith, Stone and Tutte (Duke Mathematical Journal 7, 312–340, Section 1) associate geometric square dissections with electrical networks. Otsuki (Hardness of Approximation of Graph Partitioning into Balanced Complete Bipartite Subgraphs, Section 1) defines the corresponding balanced edge-partition problem for general graphs. Here the host is complete bipartite with specified row and column carriers. The classification follows from their incidence sums and unique coverage by arbitrary Cartesian subsets.

## References

- Truth anchor: `D5/S3/Quantum/TensorNetworks/BridgeGraph/FiveSquareNonspanning.nonspanning_iff`
- Dependency: [D5/S3/Quantum/TensorNetworks/BridgeGraph/RectangularBlockPartition](RectangularBlockPartition.md)
