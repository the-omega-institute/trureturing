# A Quadratic Gain for Path-Unique de Bruijn Subgraphs

## Abstract

A strict threshold coloring improves the extremal density of path-unique de Bruijn subgraphs.

A vertex is a word of length d over the q-letter alphabet. Positions and letters start at zero. A word of length d+1 represents the directed edge from its length-d prefix to its length-d suffix. In positive dimension the ordered pair is a de Bruijn edge exactly when the two words overlap at the d-1 common positions. Its unique edge word consists of the source word followed by the target's last letter.

**Theorem 1.1 (Uniqueness of walks of every positive length).**

$$\forall q,d,a \in \mathbb{N}, \operatorname{PathUnique}\left(\operatorname{E}\left(q, d, a\right)\right).$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.strict_edges_path_unique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

A word with a unique maximum at position j receives color d-1-j. A unique maximum in position zero with letter less than a receives color d. A word with a tied maximum receives color zero. The selected edge set E retains exactly the edges whose color increases strictly.

The color range bounds the length of any walk by d. For a walk of length k at time t, the letter at position i is the initial letter at t+i if t+i is less than d. Otherwise it is the terminal letter at t+i-k. These two cases determine every intermediate vertex for a fixed positive length and fixed endpoints.

**Theorem 1.2 (Two disjoint classes of increasing edges).**

$$\begin{aligned}\forall q,d,a \in \mathbb{N}, 1 \leq d \implies\\(d-1)\sum_{0 \leq r < q} r^{d}+(q-a)\sum_{0 \leq r < a} r^{d-1} \leq \operatorname{card}\left(\operatorname{E}\left(q, d, a\right)\right).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.strict_edges_card_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

For each interior position and each maximum letter r, deletion at that position leaves d independent letters below r. The maximum survives in both endpoints and moves one place toward the front, increasing the color.

If the first letter is at least a, the second is r below a, and all further letters are below r, the colors are d-1 and d. The first letter has q-a choices and the remaining d-1 letters give the second power sum. The position of the unique global maximum distinguishes the two classes.

Subtractions in the count are natural subtractions. When a exceeds q, the edge set equals the one at threshold q and the second term vanishes. In dimension one the retained edges are exactly the crossing pairs from a letter at least a to a letter below a. Their count is (q-a)a.

**Theorem 1.3 (The normalized count at every threshold).**

$$\begin{aligned}\forall q,d,a \in \mathbb{N}, 1 \leq d \implies\\\frac{(d-1)\sum_{0 \leq r < q} r^{d}+(q-a)\sum_{0 \leq r < a} r^{d-1}}{q^{d+1}} \leq \operatorname{rho}\left(q, d\right).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.threshold_density_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

The extremal count is the maximum cardinality of a path-unique edge set. Its normalization rho divides by the q^(d+1) available edge words.

The numerator retains both power sums exactly. For positive q, one can also pair reflected terms in the geometric sums and telescope to obtain the baseline plus ((q-a)/q)(a/q)^d/d. The two corrections are (d-1)/(2q) and (q-a)(a^(d-1)-0^(d-1))/(2q^(d+1)). The second correction vanishes at d=1 because 0^0=1. At q=0 the normalized expression is zero by Lean's division convention.

**Theorem 1.4 (The lower limit over all alphabet sizes).**

$$\forall d \in \mathbb{N}, 1 \leq d \implies \frac{d-1}{d+1}+\frac{d^{d-1}}{(d+1)^{d+1}} \leq \operatorname{liminf}_{q\to \infty} \operatorname{rho}\left(q, d\right).$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DeBruijn/PathUnique.result` (`✓ std3`). ∎

*Resolves.* `Problems/cao-wei-zhang-debruijn-quadratic-gain` (proved) by `D5/S1/Words/DeBruijn/PathUnique.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cao-wei-zhang-debruijn-quadratic-gain","declaration_gid":"D5/S1/Words/DeBruijn/PathUnique.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Jiacheng Cao, Xin Wei and Xiande Zhang (2026). *On the bounds of maximum path-unique subgraph of de Bruijn graph*. URL: <https://arxiv.org/pdf/2611.32249v1>.

*Commentary.*

Set a equal to q minus the integer quotient of q by d+1. Then a/q approaches d/(d+1), and the quotient error and both power-sum corrections vanish at fixed d. For t = 1-a/q in the unit interval, the arithmetic–geometric mean inequality on t and d copies of (1-t)/d bounds the threshold contribution t(1-t)^d/d by its value at t = 1/(d+1). Lemma III.2 of Cao, Wei and Zhang identifies the limit of the normalized extremal count with M(d). The displayed lower bound implies the preregistered gain 1/(4d²) for every d at least three.

## References

- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.result`
- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.strict_edges_card_lower`
- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.strict_edges_path_unique`
- Truth anchor: `D5/S1/Words/DeBruijn/PathUnique.threshold_density_lower`
