# Painter's strategy with a clique of size 42m

## Abstract

Painter wins on the balanced bipartite join with a clique of size 42m.

**Theorem 1.1 (A clique of size 42m suffices).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/PaintUpper.sikora_paintable_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/PaintUpper.sikora_paintable_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Witold Sikora (2026). *An Alon–Tarsi Analogue Of Ohba's Theorem*. URL: <https://arxiv.org/html/2611.37757v1>.

*Commentary.*

For every positive natural m, the join with a clique of size 42m is paintable with 42m + 2 tokens per vertex.

Write r for the remaining clique size and let the side weights be the sums of 2 to the power r divided by 2 to the power t. The clique invariant gives every remaining clique vertex at least r + s tokens, with s equal to 2, 1 or 0 in the three phases. A marked surviving side vertex doubles its weight on a side reply. On a clique reply it keeps its weight, while an unmarked side vertex halves its weight. These identities apply even when a positive token count is one.

On rounds with no clique marks, Painter chooses the side with the greater scaled marked weight, which preserves the potential bound. On a clique-marked round, the first and second phases switch to the next phase by painting the marked vertices of side A and side B respectively when that side's unmarked weight is at most one eighth. That reply may be empty. Otherwise Painter paints one marked clique vertex, which lowers the active potential by at least one sixteenth.

The first potential is the sum of the side weights, initially m/2. Sixteen times that potential plus 34m fits inside r. The second potential is 8m times the side A weight plus the side B weight, initially at most 2m. Sixteen times the second potential plus 2m fits inside r. The reserves keep both sides safe before the second switch. After the second switch their total weight is at most five eighths. A remaining vertex with zero tokens would have weight at least one, so Painter can finish by taking a marked clique vertex whenever possible and otherwise using the unscaled side rule.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/PaintUpper.sikora_paintable_upper`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/PaintGame](PaintGame.md)
