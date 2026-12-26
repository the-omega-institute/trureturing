# Root paths and distances in a tree

## Abstract

A graph is a tree exactly when it has a level function for some root, and the distance of two vertices of a tree is determined by their levels and by the number of edges that their root paths share.

All graphs are simple and may be infinite. The distance $\operatorname{dist}_{G}(v, w)$ is the length of a shortest walk between two vertices, and it is zero by convention when there is no walk. A tree is a connected graph without cycles; in a tree any two vertices are joined by exactly one path.

**Definition 1.1 (The common part of two root paths).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(G : \operatorname{Graph}(V))(o, v, a : V),\;\operatorname{common}_{G,o}(v, a)=\\&\quad \operatorname{sup}\{n \in \mathbb{N} \mid \exists (P : \operatorname{Path}_{G}(o, v))(R : \operatorname{Path}_{G}(o, a)),\\&\quad \quad n \leq \lvert P \rvert \land n \leq \lvert R \rvert \land \forall (m : \mathbb{N}),\;m \leq n \Rightarrow P(m)=R(m)\}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.commonEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here $\lvert P \rvert$ is the number of edges of the path $P$, and $P(m)$ is the vertex that $P$ reaches after $m$ edges. In a tree the two paths are unique, and the number counts the edges before they separate. It is also known as the Gromov product of $v$ and $a$ with base point $o$. The Gromov product of a metric space is defined by a formula in the distances; for a tree the distance theorem on this page is that formula.

**Definition 1.2 (Level functions).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(G : \operatorname{Graph}(V))(o : V)(l : V \to \mathbb{N}),\;\operatorname{Level}(G, o, l) \Leftrightarrow\\&\quad (\forall (v : V),\;l(v)=0 \Leftrightarrow v=o)\\&\quad \land (\forall (v, w : V),\;\operatorname{Adj}_{G}(v, w) \Rightarrow l(w)=l(v)+1 \lor l(v)=l(w)+1)\\&\quad \land (\forall (v : V),\;l(v) \neq 0 \Rightarrow \exists (w : V),\;\operatorname{Adj}_{G}(v, w) \land l(v)=l(w)+1)\\&\quad \land (\forall (v, w, u : V),\;\operatorname{Adj}_{G}(v, w) \Rightarrow \operatorname{Adj}_{G}(v, u) \Rightarrow l(v)=l(w)+1 \Rightarrow l(v)=l(u)+1 \Rightarrow w=u)\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.IsLevel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Only the root has level zero, neighbours differ by one level, and every other vertex has exactly one neighbour one level below it.

**Theorem 1.3 (Level functions characterize trees).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(G : \operatorname{Graph}(V))(o : V)(l : V \to \mathbb{N}),\\&\quad \operatorname{Level}(G, o, l) \Leftrightarrow \operatorname{Tree}(G) \land \forall (v : V),\;l(v)=\operatorname{dist}_{G}(o, v)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.isLevel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

To prove that a graph is a tree it is therefore enough to guess the distance from one vertex and to check the four local conditions.

If $l$ is a level function, then stepping down repeatedly leads from every vertex to $o$, so the graph is connected and $l$ is the distance from $o$. A cycle would have a vertex of highest level with two different neighbours below it. Conversely, in a tree the neighbour below a vertex is the next vertex on the path to the root.

**Theorem 1.4 (Distance from levels and overlap).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(G : \operatorname{Graph}(V)),\;\operatorname{Tree}(G) \Rightarrow \forall (o, v, a : V),\\&\quad \operatorname{dist}_{G}(v, a)+2\operatorname{common}_{G,o}(v, a)=\operatorname{dist}_{G}(o, v)+\operatorname{dist}_{G}(o, a)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.dist_add_two_mul_commonEdges` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The path from $v$ to $a$ goes down to the point where the two root paths separate and up again. The common part is counted in both levels but not in the distance.

**Theorem 1.5 (The overlap depends on finitely many edges).**

$$\begin{aligned}&\forall (V : \operatorname{Type})(G : \operatorname{Graph}(V)),\;\operatorname{Tree}(G) \Rightarrow \forall (o, v, w, a : V)(P : \operatorname{Path}_{G}(o, v))(R : \operatorname{Path}_{G}(o, w)),\\&\quad (\forall (m : \mathbb{N}),\;m \leq \operatorname{dist}_{G}(o, a) \Rightarrow P(m)=R(m)) \Rightarrow \operatorname{common}_{G,o}(v, a)=\operatorname{common}_{G,o}(w, a)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.commonEdges_congr` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The overlap with the path to $a$ is at most the level of $a$. So it depends only on that many edges of the path to $v$. If $P$ is shorter than $m$, then $P(m)$ is its last vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.IsLevel`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.commonEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.commonEdges_congr`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.dist_add_two_mul_commonEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.isLevel_iff`
