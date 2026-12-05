# The least paint threshold grows linearly

## Abstract

Sikora's Question 9.5 has a linear paint threshold.

**Theorem 1.1 (The least successful clique size).**

$$\forall m \in \mathbb{N},\; 0 < m \Rightarrow \left(\exists k \in \mathbb{N},\; \left(\operatorname{Paint}\left(m, k\right) = k + 2 \land \left(\forall j \in \mathbb{N},\; \operatorname{Paint}\left(m, j\right) = j + 2 \Rightarrow k \le j\right)\right) \land \left(m - 2 \le k \land k \le 42 \cdot m\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/PaintThreshold.sikora_question_9_5` (`✓ std3`). ∎

*Resolves.* `Problems/sikora-2026-paint-threshold` (proved) by `D5/S3/Combinatorics/Graph/Coloring/PaintThreshold.sikora_question_9_5`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sikora-2026-paint-threshold","declaration_gid":"D5/S3/Combinatorics/Graph/Coloring/PaintThreshold.sikora_question_9_5","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1>.

*Commentary.*

Paint(m, j) is the least uniform winning token budget of the complete multipartite graph with two size-m parts and j singleton parts. This graph is the join of the balanced complete bipartite graph and a j-clique. The subtraction m − 2 is in the natural numbers.

The clique of size 42m succeeds. Select the least successful size. Every size k with k + 3 at most m fails, so this least size is at least m − 2. For m at least four, the lower bound is at least m/2, giving linear order.

At k = 0 the clique is empty. For m = 1 the graph is complete, giving threshold zero. For m = 2 the graph at k = 0 is a four-cycle and the source's quadratic bound is zero. These are small-case deductions. The threshold theorem takes m positive.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/PaintThreshold.sikora_question_9_5`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/PaintLower](PaintLower.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/PaintUpper](PaintUpper.md)
