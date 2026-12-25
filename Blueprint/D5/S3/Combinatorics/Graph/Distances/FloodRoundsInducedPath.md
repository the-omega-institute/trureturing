# Flood-fill rounds and longest induced paths

## Abstract

The rounds of a flood fill count distance from the seed, and the slowest floods of a graph are its longest induced paths.

Let G be a simple graph on a vertex set V. Call the vertices in a set O open and start a wave from the open vertices of a seed set S. In each round the wave spreads to all open neighbours. How many rounds change the wave, and how large can this number be when O and S vary? Neither the graph nor the sets have to be finite. The set of open vertices need not be connected.

**Definition 1.1 (One round).**

$$F(w)=\{v\in O\mid v\in w \lor \exists u\in w, u\sim v\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.floodStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The symbol u ~ v means that u and v are adjacent in G. The new wave consists of the open vertices that lie in w or have a neighbour in w.

**Definition 1.2 (The wave).**

$$W_{0}=\{v\in O\mid v\in S\},\quad W_{t+1}=F(W_{t})$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.flood` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set W_t is the wave after t rounds. Seed vertices outside O are deleted before the first round.

**Definition 1.3 (The number of changing rounds).**

$$R(O,S)=\lvert\{t\in \mathbb{N}\mid W_{t+1}\neq W_{t}\}\rvert$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.floodRounds` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value is a natural number or infinity. The index t stands for round t + 1.

**Definition 1.4 (Distance from the open seed).**

$$d(v)=\operatorname{inf}_{s\in O, s\in S} \operatorname{dist}_{G[O]}(s,v)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.seedDist` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here v is a vertex of O and the distance is measured in the subgraph induced on O, so only routes through open vertices count. It is infinite when no open seed vertex can be reached from v.

**Theorem 1.5 (The changing rounds are the first R rounds, and R is the largest finite distance).**

$$\begin{aligned}&\forall t\in \mathbb{N},\quad W_{t+1}\neq W_{t} \iff t<R(O,S),\\&R(O,S)=\operatorname{sup}_{v\in O, d(v)\neq \infty} d(v),\\&(\exists v\in O, d(v)\neq \infty \land d(v)=R(O,S)) \iff (\exists s\in S, s\in O) \land R(O,S)\neq \infty,\\&\lvert O\rvert<\infty \implies R(O,S)\neq \infty\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.flood_rounds_eq_largest_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement holds for all sets O and S of vertices. The first line says that exactly the rounds 1, ..., R(O,S) change the wave. In the second line the supremum is taken in the natural numbers with infinity. It is 0 when no vertex of O has finite distance, which happens exactly when O contains no vertex of S. The third line says exactly when the supremum is attained: O must contain a vertex of S, and the number of changing rounds must be finite. The last line says that it is finite whenever O is finite.

By induction on t, the wave W_t is the set of open vertices at distance at most t from the open seed. So round t + 1 changes the wave exactly when some vertex has distance t + 1. A vertex at finite distance n + 1 has an open neighbour at distance n, hence the indices of the changing rounds form an initial segment of the natural numbers, and an initial segment is determined by its size.

What the third line needs is a finite number of rounds, not a finite set O. If O is infinite and any two distinct vertices of O are adjacent, a single seed vertex in O gives R(O,S) = 1, and every other vertex of O is at distance 1. If O is an infinite path seeded at its first vertex, every round changes the wave, so R(O,S) is infinite, while every distance is finite.

An induced path with k edges is a sequence of k + 1 distinct vertices in which two vertices are adjacent exactly when they are consecutive. In other words, it is an embedding f of the path graph on the vertices 0, ..., k into G as an induced subgraph. Below, Path_{k+1} is this path graph and Emb(Path_{k+1}, G) is the set of these embeddings, written pathGraph (k + 1) ↪g G in Lean. P(S) is the set of the numbers k for which G has an induced path f(0), ..., f(k) with f(0) in S and with f(1), ..., f(k) outside S. P is the set of the numbers k for which G has an induced path with k edges.

**Theorem 1.6 (The largest number of rounds is the length of a longest induced path).**

$$\begin{aligned}&\forall S\subseteq V, S\neq \varnothing, \forall k\in \mathbb{N},\\&\quad (\exists O\subseteq V, R(O,S)=k) \iff k\in P(S),\\&\forall S\subseteq V, S\neq \varnothing, \forall m\in \mathbb{N},\\&\quad m=\max\{R(O,S)\mid O\subseteq V\} \iff m=\max P(S),\\&V\neq \varnothing \implies \forall m\in \mathbb{N},\\&\quad (m=\max\{R(O,S)\mid O,S\subseteq V\} \iff m=\max P)\\&\quad \land (m=\max\{R(O,\{s\})\mid O\subseteq V, s\in V\} \iff m=\max P),\\&\lvert V\rvert<\infty \implies (\forall S\subseteq V, S\neq \varnothing, \exists m\in \mathbb{N}, m=\max P(S))\\&\quad \land (V\neq \varnothing \implies \exists m\in \mathbb{N}, m=\max P),\\&P(S)=\{k\mid \exists f\in \operatorname{Emb}(\operatorname{Path}_{k+1},G), f(0)\in S \land \forall i\neq 0, f(i)\in V\setminus S\},\\&P=\{k\mid \exists f\in \operatorname{Emb}(\operatorname{Path}_{k+1},G)\}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.max_flood_rounds_eq_longest_induced_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a natural number m and a set A, the equation m = max A means that m belongs to A and that every element of A is at most m. In particular, a set of round numbers with such a maximum does not contain infinity. The first clause describes all finite round numbers for a fixed seed set, not only the largest one. The second clause says that the largest number of rounds and the length of a longest path from S are the same number, and that one exists exactly when the other does. The third clause lets the seed vary, over all sets and over single vertices. The last clause says that the maxima exist in a finite graph.

Suppose that R(O,S) = k with k at least 1. Then some vertex of O has distance k from the open seed. Stepping back one unit of distance at a time gives vertices f(0), ..., f(k) with f(i) at distance i and with consecutive vertices adjacent. Distances of adjacent open vertices differ by at most 1, so there are no other edges among the f(i). The vertices of S in O are those at distance 0, so only f(0) lies in S. For k = 0 a single vertex of S is such a path.

Conversely, let O consist of the vertices of such a path. The open seed is f(0) alone, and after t rounds the wave is f(0), ..., f(t), up to the end of the path. Exactly k rounds change it. If R(O,S) is infinite, there are vertices at every distance, so there are induced paths of every length and neither side has a maximum. This gives the second clause. For the third, the start of any induced path can serve as a one-vertex seed. In a finite graph the number of vertices bounds the length of induced paths, so the maxima exist.

The vertex set need not be finite for the maxima to agree. In an infinite graph in which any two distinct vertices are adjacent, every longest induced path has one edge, and one round is the maximum for a one-vertex seed. The seed set in the first two clauses must be nonempty. For the empty seed there are 0 changing rounds, but there is no path that starts in S. The vertex set in the third clause must be nonempty for the same reason. If S is the whole vertex set, only k = 0 occurs, although G may have long induced paths. So the condition that the path avoids S after its start cannot be dropped.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.flood`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.floodRounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.floodStep`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.flood_rounds_eq_largest_distance`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.max_flood_rounds_eq_longest_induced_path`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FloodRoundsInducedPath.seedDist`
