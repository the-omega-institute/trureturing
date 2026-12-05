# Cycle gaps and connected-set grafting

## Abstract

A strict estimate for the gaps of a marked cycle yields the count decrease in a smaller-chain graft. A one-vertex separation in a finite simple graph gives the attachment identity for connected induced vertex sets.

**Theorem 1.1 (Strict marked-cycle gap).**

$$\forall (k, r, s, \delta : \mathbb{N}), \forall (g : \operatorname{List}\left(\mathbb{N}\right)), ((0 < r) \land ((0 < s) \land ((r \le \delta) \land ((k = r + s + \operatorname{sum}\left(g\right)) \land ((\exists (j : \mathbb{N}), (0 < j) \land (g = [j])) \lor ((\exists (j : \mathbb{N}), (j \in g) \land (\delta \le j)) \lor (\exists (p, w : \mathbb{N}), (0 < p) \land ((0 < w) \land ((g = [p, w]) \land ((\delta \le p + w) \land (\delta \le s))))))))))) \longrightarrow \operatorname{choose}\left(k, 2\right) \cdot (r \cdot s) < \lfloor k^{2}/4\rfloor \cdot (1 + \operatorname{choose}\left((r + s), 2\right) + \operatorname{sumChooseTwo}\left(g\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.strict_cycle_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The function sumChooseTwo sums choose(j, 2) over the entries j of the complementary gap list. A proper connected set containing the marked sites omits an interval in a single gap. For a site at distances r and s from the adjacent marks, r s of the omitted intervals contain that site. The comparison uses the single complementary gap, an unsplit segment of length at least delta, or the complementary segment split by the parent site. Only the split segments of total length two, three and four can produce positive deficit in the last case.

**Definition 1.2 (Rooted excess of a chain).**

$$\forall (q, c : \mathbb{N}), \forall (A : \operatorname{List}\left(\operatorname{Bool}\left(\right)\right)), (\operatorname{chainExcess}\left(q, c, []\right) = 0) \land ((\operatorname{chainExcess}\left(q, c, \operatorname{cons}\left(\operatorname{false}\left(\right), A\right)\right) = 1 + \operatorname{chainExcess}\left(q, c, A\right)) \land (\operatorname{chainExcess}\left(q, c, \operatorname{cons}\left(\operatorname{true}\left(\right), A\right)\right) = q + (c + 1) \cdot \operatorname{chainExcess}\left(q, c, A\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.chainExcess` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A bridge adds one. A cycle multiplies the previous excess by c+1 and adds q. Here q is the excess through one cycle terminal, and c+1 is the count through both antipodal terminals.

**Theorem 1.3 (Strict comparison for the smaller-chain graft).**

$$\forall (I : Type), \forall (M : \operatorname{Finset}\left(I\right)), \forall (w : I \to \mathbb{N}), \forall (k, \delta : \mathbb{N}), \forall (r, s : I \to \mathbb{N}), \forall (g : I \to \operatorname{List}\left(\mathbb{N}\right)), \forall (A : \operatorname{List}\left(\operatorname{Bool}\left(\right)\right)), \forall (v, y : \mathbb{N}), ((\exists (i : I), (i \in M) \land (0 < w\left(i\right))) \land ((\forall (i : I), (i \in M) \longrightarrow 0 < r\left(i\right)) \land ((\forall (i : I), (i \in M) \longrightarrow 0 < s\left(i\right)) \land ((\forall (i : I), (i \in M) \longrightarrow r\left(i\right) \le \delta) \land ((\forall (i : I), (i \in M) \longrightarrow k = r\left(i\right) + s\left(i\right) + \operatorname{sum}\left(g\left(i\right)\right)) \land ((\forall (i : I), (i \in M) \longrightarrow (\exists (j : \mathbb{N}), (0 < j) \land (g\left(i\right) = [j])) \lor ((\exists (j : \mathbb{N}), (j \in g\left(i\right)) \land (\delta \le j)) \lor (\exists (p, w : \mathbb{N}), (0 < p) \land ((0 < w) \land ((g\left(i\right) = [p, w]) \land ((\delta \le p + w) \land (\delta \le s\left(i\right)))))))) \land ((3 \le k) \land (\delta \le k)))))))) \longrightarrow \mathrm{let} q = \operatorname{choose}\left(k, 2\right), \mathrm{let} c = q - \lfloor k^{2}/4\rfloor, \mathrm{let} u = \operatorname{chainExcess}\left(q, c, A\right), ((0 < u) \land (u \le v)) \longrightarrow \mathrm{let} T = i \mapsto 1 + \operatorname{choose}\left((r\left(i\right) + s\left(i\right)), 2\right) + \operatorname{sumChooseTwo}\left(g\left(i\right)\right), \mathrm{let} x = q + \sum_{i \in M} w\left(i\right) \cdot T\left(i\right), \mathrm{let} z = q - \delta \cdot (k - \delta) + \sum_{i \in M} w\left(i\right) \cdot (T\left(i\right) - r\left(i\right) \cdot s\left(i\right)), (\operatorname{chainExcess}\left(q, c, \operatorname{reverse}\left(A\right)\right) + (c + 1)^{\operatorname{countTrue}\left(A\right)} \cdot v) \cdot \operatorname{min}\left(x, y\right) < u \cdot x + v \cdot y + u \cdot v \cdot z$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.strict_graft_of_marked_gaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each nonempty set of required sites the gap inequality is multiplied by the product of the corresponding branch excesses. A positive weight, for example that of the parent singleton, makes the resulting inequality strict. The constant coefficients are q and q minus the product of the two arc lengths between the child sites. In the chain recurrence only bridges can make the two terminal excesses differ. The squared distance bound and the estimate on the reversed bridge contribution give the displayed strict comparison. In the branching-cycle reduction for arXiv:2612.02504v1, Section 5.3(3), x and y are the two rooted excesses of the remaining core, z is its excess through both sites, and v is the second detached chain's rooted excess. The inequality consumes these quantities through their gap counts and chain recurrence.

**Definition 1.4 (Connected induced sets through a root).**

$$\forall (V : Type), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), \forall (U : \operatorname{Set}\left(V\right)), \operatorname{RootedSets}\left(G, a, U\right) = \{S : \operatorname{Set}\left(V\right) \mid (S \subseteq U) \land ((a \in S) \land (\operatorname{Connected}\left(\operatorname{induce}\left(G, S\right)\right)))\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.RootedSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier of the induced graph is the vertex subset S. The connectedness predicate includes nonemptiness.

**Theorem 1.5 (Rooted count at a one-vertex separation).**

$$\forall (V : Type), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), \forall (L, R : \operatorname{Set}\left(V\right)), ((a \in L) \land ((a \in R) \land ((\forall (x : V), ((x \in L) \land (x \in R)) \longrightarrow x = a) \land (\forall (x, y : V), ((x \in L) \land ((y \in R) \land (\operatorname{Adj}\left(G, x, y\right)))) \longrightarrow (x = a) \lor (y = a))))) \longrightarrow \operatorname{card}\left(\operatorname{RootedSets}\left(G, a, L \cup R\right)\right) = \operatorname{card}\left(\operatorname{RootedSets}\left(G, a, L\right)\right) \cdot \operatorname{card}\left(\operatorname{RootedSets}\left(G, a, R\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.rooted_count_at_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict a connected set through the root to each side. A walk projects to each side by sending the opposite side to the root and deleting any resulting stationary steps. The inverse takes the union of the two restrictions.

**Definition 1.6 (Connected induced vertex sets).**

$$\forall (V : Type), \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (U : \operatorname{Set}\left(V\right)), \operatorname{ConnectedSets}\left(G, U\right) = \{S : \operatorname{Set}\left(V\right) \mid (S \subseteq U) \land (\operatorname{Connected}\left(\operatorname{induce}\left(G, S\right)\right))\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.ConnectedSets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each vertex set contributes once regardless of how many spanning subgraphs it has.

**Theorem 1.7 (Total connected-set count at a one-vertex separation).**

$$\forall (V : Type), [\operatorname{Finite}\left(V\right)], \forall (G : \operatorname{SimpleGraph}\left(V\right)), \forall (a : V), \forall (L, R : \operatorname{Set}\left(V\right)), ((a \in L) \land ((a \in R) \land ((\forall (x : V), ((x \in L) \land (x \in R)) \longrightarrow x = a) \land (\forall (x, y : V), ((x \in L) \land ((y \in R) \land (\operatorname{Adj}\left(G, x, y\right)))) \longrightarrow (x = a) \lor (y = a))))) \longrightarrow \operatorname{card}\left(\operatorname{ConnectedSets}\left(G, L \cup R\right)\right) = \operatorname{card}\left(\operatorname{RootedSets}\left(G, a, L\right)\right) \cdot \operatorname{card}\left(\operatorname{RootedSets}\left(G, a, R\right)\right) + (\operatorname{card}\left(\operatorname{ConnectedSets}\left(G, L \setminus \{a\}\right)\right) + \operatorname{card}\left(\operatorname{ConnectedSets}\left(G, R \setminus \{a\}\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.connected_count_at_cut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A connected set either contains the root and splits into two rooted sets, or avoids the root and lies on exactly one side. This identity supplies the attachment count in the bundle comparison and the rooted chain graft.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.ConnectedSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.RootedSets`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.chainExcess`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.connected_count_at_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.rooted_count_at_cut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.strict_cycle_gap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/CycleGraft.strict_graft_of_marked_gaps`
