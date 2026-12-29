# Zero-sum scores and antagonistic play with three moves

## Abstract

Either spacing condition in Conjecture 16 gives score agreement at every heap.

**Theorem 1.1 (Agreement at every heap).**

$$\forall a,b,c,h: \mathbb{N}, 0<a\implies a<b\implies b<c\implies (b \le 2 \times a \lor b+a \le c)\implies \operatorname{scoreAt}\left([a, b, c], h\right)=(\operatorname{firstAt}\left([a, b, c], h\right) : \mathbb{Z})-(\operatorname{secondAt}\left([a, b, c], h\right) : \mathbb{Z})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen.conjecture16` (`✓ std3`). ∎

*Resolves.* `Problems/bhagat-kulkarni-larsson-murali-conjecture-16` (proved) by `D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen.conjecture16`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"bhagat-kulkarni-larsson-murali-conjecture-16","declaration_gid":"D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen.conjecture16","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Anjali Bhagat; Tanmay Kulkarni; Urban Larsson; Divya Murali (2026). *Tie-breaking in self interest cumulative subtraction games*. URL: <https://arxiv.org/abs/2510.24280v2>.

*Commentary.*

The zero-sum recurrence maximizes the move minus the continuation score. The antagonistic recurrence maximizes the mover's payoff, then minimizes the opponent's payoff among ties. A legal move realizing both extrema gives scoreAt as the integer difference of firstAt and secondAt by induction. For a legal move of size s, the payoff candidate is s plus the opponent's payoff at the smaller heap, paired with the mover's payoff there. The payoff table selects an optimal legal candidate, using zero only at terminal heaps.

The proof follows AlyciaBHZ's block induction and two-move comparison. The narrower moves and the largest move determine the two alternating phases. In the intermediate spacing range, add the difference between the largest and middle move repeatedly until the remainder reaches the middle-move cutoff. The first crossing determines the profile used in the induction.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen.conjecture16`
- Dependency: [D5/S3/Combinatorics/Games/SubtractionGameTransitions](SubtractionGameTransitions.md)
