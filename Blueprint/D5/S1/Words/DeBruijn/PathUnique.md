# A Quadratic Gain for Path-Unique de Bruijn Subgraphs

## Abstract

A strict threshold coloring improves the extremal density of path-unique de Bruijn subgraphs.

A vertex is a word of length d over the q-letter alphabet. Positions and letters start at zero. A word of length d+1 represents the directed edge from its length-d prefix to its length-d suffix.

**Theorem 1.1 (The edge word of an overlapping pair).**

$$\begin{aligned}\forall q,d \in \mathbb{N}, 0 < d \implies \forall u,v \in (\operatorname{Fin}\left(q\right))^{d},\\(\exists! e \in (\operatorname{Fin}\left(q\right))^{d+1}, \operatorname{prefix}\left(e\right)=u \land \operatorname{suffix}\left(e\right)=v) \iff \forall i \in \operatorname{Fin}\left(d-1\right), \operatorname{u}\left(i+1\right)=\operatorname{v}\left(i\right).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.endpoints_iff_overlap` (`✓ std3`). ∎

*Citation.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

The first d letters are the source vertex, and the final letter comes from the target vertex. The overlap identity then fixes the target at every other position.

**Theorem 1.2 (Uniqueness of walks of every positive length).**

$$\forall q,d,a \in \mathbb{N}, \operatorname{PathUnique}\left(\operatorname{E}\left(q, d, a\right)\right).$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.strict_edges_path_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

A word with a unique maximum at position j receives color d-1-j. A unique maximum in position zero with letter less than a receives color d. A word with a tied maximum receives color zero. The selected edge set E retains exactly the edges whose color increases strictly.

The color range bounds the length of any walk by d. For a walk of length k at time t, the letter at position i is the initial letter at t+i if t+i is less than d. Otherwise it is the terminal letter at t+i-k. These two cases determine every intermediate vertex for a fixed positive length and fixed endpoints.

**Theorem 1.3 (Two disjoint classes of increasing edges).**

$$\begin{aligned}\forall q,d,a \in \mathbb{N}, 2 \leq d \land a \leq q \implies\\(d-1)\sum_{0 \leq r < q} r^{d}+(q-a)\sum_{0 \leq r < a} r^{d-1} \leq \operatorname{card}\left(\operatorname{E}\left(q, d, a\right)\right).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.strict_edges_card_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

For each interior position and each maximum letter r, deletion at that position leaves d independent letters below r. The maximum survives in both endpoints and moves one place toward the front, increasing the color.

If the first letter is at least a, the second is r below a, and all further letters are below r, the colors are d-1 and d. The first letter has q-a choices and the remaining d-1 letters give the second power sum. The position of the unique global maximum distinguishes the two classes.

**Theorem 1.4 (A finite bound with a vanishing error).**

$$\begin{aligned}\forall q,d \in \mathbb{N}, 0 < q \land 2 \leq d \implies\\\frac{d-1}{d+1}+\frac{1}{4d^{2}}-\frac{d+1}{q} \leq \operatorname{rho}\left(q, d\right).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.threshold_density_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

The extremal count is the maximum cardinality of a path-unique edge set. Its normalization rho divides by the q^(d+1) available edge words.

Take a equal to q minus the integer quotient of q by 2d. For the two power sums, telescoping consecutive powers gives the integral leading term with an error bounded by the last power. Bernoulli's inequality gives a lower bound of one half for (a/q)^d. Integer division contributes an additional error bounded by 1/q.

**Theorem 1.5 (The lower limit over all alphabet sizes).**

$$\forall d \in \mathbb{N}, 3 \leq d \implies \frac{d-1}{d+1}+\frac{1}{4d^{2}} \leq \operatorname{liminf}_{q\to \infty} \operatorname{rho}\left(q, d\right).$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.result` (`✓ std3`). ∎

*Resolves.* `Problems/cao-wei-zhang-debruijn-quadratic-gain` (proved) by `D5/S1/Words/DeBruijn/PathUnique.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cao-wei-zhang-debruijn-quadratic-gain","declaration_gid":"D5/S1/Words/DeBruijn/PathUnique.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

The finite error tends to zero for every fixed dimension. Lemma III.2 of Cao, Wei and Zhang identifies the limit of the normalized extremal count with M(d). The improvement applies to the lower bound on M(d).

## References

- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.endpoints_iff_overlap`
- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.result`
- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.strict_edges_card_lower`
- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.strict_edges_path_unique`
- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.threshold_density_lower`
