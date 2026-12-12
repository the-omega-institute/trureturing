# Small square Cartesian partitions

## Abstract

Classify square Cartesian partitions through five nonempty blocks.

For finite row and column sets X and Y, a partition consists of a finite label set T and subsets I(t) of X and J(t) of Y of equal cardinality for each t. Each pair (x,y) belongs to exactly one I(t) × J(t). HasPartition(X,Y,k) asserts the existence of such a partition with at most k labels having J(t) nonempty. A label with J(t) empty also has I(t) empty, so both kinds of incidence ignore empty blocks.

**Theorem 1.1 (Classification through four blocks).**

$$\forall X \in Type,\; \forall Y \in Type,\; \forall k \in Nat,\; \forall a \in Nat,\; \forall b \in Nat,\; \left(\left(\operatorname{Finite}\left(X\right) \land \operatorname{Finite}\left(Y\right)\right) \land \left(\left(\operatorname{Nonempty}\left(X\right) \land \operatorname{Nonempty}\left(Y\right)\right) \land \left(1 \le k \le 4 \land \left(a = \min\left(\lvert X\rvert, \lvert Y\rvert\right) \land b = \max\left(\lvert X\rvert, \lvert Y\rvert\right)\right)\right)\right)\right) \Rightarrow \left(\operatorname{HasPartition}\left(X, Y, k\right) \Leftrightarrow \operatorname{BudgetFits}\left(k, a, b\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.small_budget_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose X and Y are nonempty and 1 ≤ k ≤ 4. Put a = min(|X|,|Y|) and b = max(|X|,|Y|). BudgetFits(k,a,b) holds when (a,b) is a positive integer multiple of one of these pairs and k is at least its displayed count. Count 1 gives (1,1). Count 2 gives (1,2). Count 3 gives (1,3) and (2,3). Count 4 gives (1,4), (2,5), (3,4) and (3,5). The equivalence gives a partition for every admitted pair, with either order of the carriers.

For a < b, take the shorter side as the rows. If no block spans those rows, every column is incident with at least two blocks. Equal block side sizes give equal total row and column incidences. The common total is at least 2b > 2a, so some row meets at least three blocks. Each column meets exactly one of those blocks and at least one other block. At most one label is available outside the chosen row's blocks, forcing a block with all b columns and therefore b rows. This contradicts a < b.

A block spanning all rows has a columns, disjoint from every other nonempty block's columns. Deleting it gives dimensions a and b − a at one less budget. Conversely choose any a columns as the strip, partition the complement, and restore the strip. A square uses a single block. The ordered pairs in the table are obtained by iterating this recurrence. The proof uses finite enumeration to relabel nonempty blocks, with empty labels available for padding.

**Theorem 1.2 (The five-by-six minimum).**

$$\forall X \in Type,\; \forall Y \in Type,\; \left(\left(\operatorname{Finite}\left(X\right) \land \operatorname{Finite}\left(Y\right)\right) \land \left(\lvert X\rvert = 5 \land \lvert Y\rvert = 6\right)\right) \Rightarrow \left(\operatorname{HasPartition}\left(X, Y, 5\right) \land \left(\forall k \in Nat,\; \operatorname{HasPartition}\left(X, Y, k\right) \Rightarrow 5 \le k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.minimum_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite X and Y of cardinalities five and six respectively, a partition exists with budget five and every admissible budget is at least five.

The first three rows meet the column triples {0,1,2} and {3,4,5}. The last two rows meet the column pairs {0,1}, {2,3} and {4,5}. These are the five blocks of Quantum Geometry §19.4.1. Transport the partition along bijections for arbitrary carriers of sizes five and six. The pair (5,6) is absent from the four-block table.

**Theorem 1.3 (Classification at budget five).**

$$\forall X \in Type,\; \forall Y \in Type,\; \forall a \in Nat,\; \forall b \in Nat,\; \left(\left(\operatorname{Finite}\left(X\right) \land \operatorname{Finite}\left(Y\right)\right) \land \left(\left(\operatorname{Nonempty}\left(X\right) \land \operatorname{Nonempty}\left(Y\right)\right) \land \left(a = \min\left(\lvert X\rvert, \lvert Y\rvert\right) \land b = \max\left(\lvert X\rvert, \lvert Y\rvert\right)\right)\right)\right) \Rightarrow \left(\operatorname{HasPartition}\left(X, Y, 5\right) \Leftrightarrow \left(a = b \lor \left(\left(a < b \land \operatorname{BudgetFits}\left(4, \min\left(a, b - a\right), \max\left(a, b - a\right)\right)\right) \lor \left(\exists d \in Nat,\; 0 < d \land \left(\left(a = 5 \cdot d \land b = 6 \cdot d\right) \lor \left(a = 6 \cdot d \land b = 7 \cdot d\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.budget_five_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take nonempty finite carriers and let a ≤ b be their sorted cardinalities. If a = b, a single square suffices. If a < b and a block spans the shorter side, removing that block leaves the two dimensions a and b − a with at most four nonempty blocks. Conversely, a partition of those dimensions extends by restoring a square on a columns.

If no block spans the shorter side, FiveSquareNonspanning.nonspanning_iff applies with five available labels and the actual number of nonempty blocks. It gives exactly five nonempty blocks and the two scaled dimension pairs (5d,6d) and (6d,7d) for d > 0. Its converse constructs a partition for each such pair.

**Theorem 1.4 (Dimension pairs with least budget five).**

$$\forall X \in Type,\; \forall Y \in Type,\; \forall a \in Nat,\; \forall b \in Nat,\; \left(\left(\operatorname{Finite}\left(X\right) \land \operatorname{Finite}\left(Y\right)\right) \land \left(\left(\operatorname{Nonempty}\left(X\right) \land \operatorname{Nonempty}\left(Y\right)\right) \land \left(a = \min\left(\lvert X\rvert, \lvert Y\rvert\right) \land b = \max\left(\lvert X\rvert, \lvert Y\rvert\right)\right)\right)\right) \Rightarrow \left(\left(\operatorname{HasPartition}\left(X, Y, 5\right) \land \left(\neg \operatorname{HasPartition}\left(X, Y, 4\right)\right)\right) \Leftrightarrow \left(\exists d \in Nat,\; 0 < d \land \left(\left(\left(\left(\left(\left(\left(\left(\left(\left(a = d \land b = 5 \cdot d\right) \lor \left(a = 2 \cdot d \land b = 7 \cdot d\right)\right) \lor \left(a = 3 \cdot d \land b = 7 \cdot d\right)\right) \lor \left(a = 3 \cdot d \land b = 8 \cdot d\right)\right) \lor \left(a = 4 \cdot d \land b = 5 \cdot d\right)\right) \lor \left(a = 4 \cdot d \land b = 7 \cdot d\right)\right) \lor \left(a = 5 \cdot d \land b = 6 \cdot d\right)\right) \lor \left(a = 5 \cdot d \land b = 7 \cdot d\right)\right) \lor \left(a = 5 \cdot d \land b = 8 \cdot d\right)\right) \lor \left(a = 6 \cdot d \land b = 7 \cdot d\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.least_five_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A partition with at most five blocks and none with at most four has minimum five, since any partition with fewer blocks also satisfies the four-block budget. The four-block classification excludes its eight earlier families. For a residual pair (p d,q d), strip restoration gives (p d,(p+q)d) or (q d,(p+q)d). The four families that first occur at budget four give eight new pairs, and the nonspanning case gives two. Together the classifications determine every minimum through five in Quantum Geometry §19.4.1, in either order and at every positive integer scale.

For this routing family, equal side cardinalities supply the block bijections in RectangularBlockPartition.unitary_exact_width. That theorem gives exact product rank equal to the number of nonempty blocks on the original local spaces. The minimum here is over the square-block routing family.

Otsuki §1 defines balanced biclique edge partitions of general graphs. See Library/QuantumRouting/otsuki2013balancedbicliques.md. Kenyon Theorem 1 bounds the number of geometric square tiles needed for rectangles with coprime sides. See Library/QuantumRouting/kenyon1996fewestsquares.md. Brooks, Smith, Stone and Tutte §1 associate a polar net to each oriented geometric squared rectangle. See Library/QuantumRouting/brooks1940squaredrectangles.md.

## References

- Truth anchor: `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.budget_five_iff`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.least_five_iff`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.minimum_five`
- Truth anchor: `D5/S3/Quantum/TensorNetworks/BridgeGraph/SquareBlockSmallPartitions.small_budget_iff`
- Dependency: [D5/S3/Quantum/TensorNetworks/BridgeGraph/FiveSquareNonspanning](FiveSquareNonspanning.md)
