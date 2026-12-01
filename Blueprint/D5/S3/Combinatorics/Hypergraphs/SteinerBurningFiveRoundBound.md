# The five-round bound for ordinary Steiner burning

## Abstract

Five ordinary burning rounds in a Steiner triple system reach at most twenty-five points.

Throughout, alpha is a linearly ordered point type. In the burning-number statement alpha is finite. A round chooses one source and adds the third points of all pairs from the preceding burned set. An internal pair has both endpoints and its third point in the burned set.

**Theorem 1.1 (At most twenty-five points in five rounds).**

$$\forall H \in \operatorname{Steiner}\left(alpha\right),\; \forall s \in \operatorname{List}\left(alpha\right),\; \operatorname{length}\left(s\right) \le 5 \Rightarrow \operatorname{card}\left(\operatorname{burned}\left(H, \emptyset, s\right)\right) \le 25$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound.burned_card_le_twentyfive` (`✓ std3`). ∎

*Citation.* Andrea C. Burgess, Peter H. Danziger, Caleb W. Jones, Trent G. Marbach, and David A. Pike (2026). *Burning Steiner Triple Systems*. URL: <https://arxiv.org/html/2608.25627v1>.

*Commentary.*

This is the five-round bound of Lemma 2.2 and Table 2.1. For each new point reached by propagation other than the source, choose one witnessing pair from the preceding set. Its block supplies three new internal pairs. Each such pair determines the new point: it is the outside endpoint or, for a pair of old points, their completion. There are at most eight burned points after four rounds. At the start of the fifth round, subtract the internal pairs from all pairs to bound the number of points added by propagation. The chosen source can add one more point.

**Theorem 1.2 (Six rounds for systems above order twenty-five).**

$$\forall H \in \operatorname{Steiner}\left(alpha\right),\; 25 < \operatorname{card}\left(alpha\right) \Rightarrow 6 \le \operatorname{burning}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound.six_le_burning_of_card_gt_twentyfive` (`✓ std3`). ∎

*Citation.* Andrea C. Burgess, Peter H. Danziger, Caleb W. Jones, Trent G. Marbach, and David A. Pike (2026). *Burning Steiner Triple Systems*. URL: <https://arxiv.org/html/2608.25627v1>.

*Commentary.*

This is the six-round consequence of Theorem 2.3 and Table 2.1. A complete run burns every point. Every doubling or tripling of the cyclic order-thirteen system has order twenty-seven or thirty-nine, so it takes at least six ordinary rounds. The cyclic system formed by translating the triples {0,1,4} and {0,2,7} modulo thirteen takes exactly five rounds. Hence either construction strictly increases its ordinary burning number.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound.burned_card_le_twentyfive`
- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/SteinerBurningFiveRoundBound.six_le_burning_of_card_gt_twentyfive`
- Dependency: [D5/S3/Combinatorics/Hypergraphs/BoseTriplingBurningRefutation](BoseTriplingBurningRefutation.md)
