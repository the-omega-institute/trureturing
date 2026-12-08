# Lopsided Haxell independent transversals

## Abstract

Local degree-sum bounds provide an independent set choosing exactly one vertex from each disjoint nonempty part.

**Theorem 1.1 (An independent exact transversal).**

$$\forall (V: Type_{u}), [Fintype\left(V\right)] [DecidableEq\left(V\right)] \forall (H: SimpleGraph\left(V\right)), [DecidableRel\left(\operatorname{SimpleGraph}.\operatorname{Adj}\left(H\right)\right)] \forall (I: Type_{v}), [Fintype\left(I\right)] \forall (D: Nat), \forall (d: I \to Nat), \forall (P: I \to Finset\left(V\right)), (Pairwise\left((i: I \mapsto (j: I \mapsto Disjoint\left(P\left(i\right), P\left(j\right)\right)))\right)) \Rightarrow ((\forall (i: I), \operatorname{Finset}.\operatorname{Nonempty}\left(P\left(i\right)\right)) \Rightarrow ((\forall (i: I), d\left(i\right) \le D) \Rightarrow ((\forall (i: I), \forall (x: V), (x \in P\left(i\right)) \Rightarrow (\operatorname{SimpleGraph}.\operatorname{degree}\left(H, x\right) \le d\left(i\right))) \Rightarrow ((\forall (i: I), (1 \le d\left(i\right)) \Rightarrow (\operatorname{Nat}.\operatorname{add}\left(D, d\left(i\right)\right) \le \operatorname{Finset}.\operatorname{card}\left(P\left(i\right)\right))) \Rightarrow (\exists (T: Finset\left(V\right)), (\operatorname{SimpleGraph}.\operatorname{IsIndepSet}\left(H, (T: Set\left(V\right))\right)) \land ((T \subseteq \operatorname{Finset}.\operatorname{biUnion}\left(\operatorname{Finset}.\operatorname{univ}, P\right)) \land (\forall (i: I), \operatorname{Finset}.\operatorname{card}\left(\operatorname{Finset}.\operatorname{inter}\left(T, P\left(i\right)\right)\right) = 1)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Transversals/Haxell.exists_isIndepSet_card_inter_eq_one_of_degree_add_max_le` (`✓ std3`). ∎

*Citation.* Formal Papers Team (2026). *Lopsided independent transversals in formal-papers*. URL: <https://github.com/google-deepmind/formal-papers/blob/658b2fbcb57f796710fef90180ea45e5f169d282/PaperLib/Combinatorics/SimpleGraph/VertexStability/King.lean>.

*Commentary.*

Let V and I be finite types with Fintype instances, let V have decidable equality, and let H be a simple graph on V with decidable adjacency. Let P assign a finite vertex set to each index. Suppose the parts are pairwise disjoint and nonempty. For natural numbers D and d(i), suppose d(i) is at most D and every vertex in P(i) has degree at most d(i). Require |P(i)| at least D+d(i) only for indices with d(i) at least one. There is a finite H-independent set T contained in the union of the P(i), with |T intersect P(i)| exactly one for every index.

Both empty index and empty vertex types are included. If there are no indices, the empty set is an exact transversal. Nonemptiness of a part is required separately from the size condition. A zero-degree part needs no bound involving D: each of its vertices is isolated, so one can add a chosen vertex without creating an edge. Positive and zero local degrees can occur in the same family.

For positive local degrees, extend a partial transversal using a feasible sequence of independent vertices. Each successive vertex reaches a new cluster of represented parts. Counting neighbors leaves an available next vertex. If it has no neighbor in the partial transversal, insertion either completes the transversal or improves an earlier cluster digit. Otherwise append it to the feasible sequence. A finite positional weight strictly decreases in either improvement branch. Induction on that weight completes the extension, and induction on the number of parts yields a full transversal. Add the isolated representatives and then select one vertex from each intersection. Pairwise disjointness gives exact-one intersections, while taking the image of this selection gives containment in the parts union.

One consequence concerns any ambient metric space X and any real radius R. Let I be finite, let N be a natural number at least one, and suppose every actual closed ball of radius R is finite and has at most N elements. If pairwise disjoint finite lists L(i) each have at least 4N elements, there is a choice y(i) in L(i) with dist(y(i),y(j)) greater than R whenever i differs from j. Restrict the distance-conflict graph to the finite union of the lists, joining distinct vertices at distance at most R. Its neighbor set injects into the actual ambient closed ball, so each local degree is at most N. Apply the transversal theorem with D=N and constant d(i)=N; its size threshold 2N follows from 4N. Exact-one intersections choose representatives, and disjointness makes representatives from different lists distinct. Independence then gives the strict distance bound. The reduction includes negative R and empty I and requires no finiteness assumption on X.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Transversals/Haxell.exists_isIndepSet_card_inter_eq_one_of_degree_add_max_le`
