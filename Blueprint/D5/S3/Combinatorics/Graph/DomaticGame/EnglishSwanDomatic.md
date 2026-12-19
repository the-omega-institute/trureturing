# Changing the starter in the domatic game

## Abstract

Changing the starter changes the domatic game number by at most one.

**Definition 1.1 (Players).**

$$\operatorname{Player}: \operatorname{Type}$$

*Formalization.* `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.Player` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Player is the inductive type with the two constructors Player.alice and Player.bob.

**Definition 1.2 (The opposite player).**

$$\begin{aligned}\operatorname{Player.other}\left(\operatorname{Player.alice}\right) = \operatorname{Player.bob}\\\operatorname{Player.other}\left(\operatorname{Player.bob}\right) = \operatorname{Player.alice}\end{aligned}$$

*Formalization.* `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.other` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Player.other swaps the two constructors.

**Definition 1.3 (Partial boards).**

$$\forall V C: \operatorname{Type}, \operatorname{Board}\left(V, C\right) = \left(V \to \operatorname{Option}\left(C\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.Board` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At a vertex, none means uncolored and some c records the assigned color c.

**Definition 1.4 (Winning from a partial board).**

$$\forall V: \operatorname{Type}, [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Fintype}\left(V\right)] \forall G: \operatorname{SimpleGraph}\left(V\right), \forall C: \operatorname{Type}, \forall X: \operatorname{Player}, \forall p: \operatorname{Board}\left(V, C\right), \operatorname{Wins}\left(G, X, p\right) \Leftrightarrow \operatorname{WinsIn}\left(G, \operatorname{Finset.card}\left(\operatorname{uncolored}\left(p\right)\right), X, p\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.Wins` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The function uncolored filters the finite vertex set for entries equal to none. WinsIn recurses on the resulting count. At zero moves it requires, for every vertex and color, a vertex in that closed neighborhood assigned that color. With n + 1 moves, Alice needs an uncolored vertex and a color whose assignment gives a win with n moves and Bob to play. Bob's clause requires a win with n moves and Alice to play after every assignment of a color to an uncolored vertex. An assignment updates the chosen entry to some c and leaves the other entries as they were. The owner exposes WinsIn, Covered, empty, place and uncolored for proofs that compute small games or reason about partially played games.

**Definition 1.5 (Winning from the empty board).**

$$\forall V: \operatorname{Type}, [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Fintype}\left(V\right)] \forall G: \operatorname{SimpleGraph}\left(V\right), \forall X: \operatorname{Player}, \forall C: \operatorname{Type}, \operatorname{WinsFromStart}\left(G, X, C\right) \Leftrightarrow \operatorname{Wins}\left(G, X, (v \mapsto \operatorname{none})\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.WinsFromStart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The third argument of WinsFromStart is the palette type C. The board supplied to Wins has type Board V C and is none at every vertex. Both winning predicates use decidable equality and a finite vertex type.

**Definition 1.6 (The winning palette maximum).**

$$\forall V: \operatorname{Type}, [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Fintype}\left(V\right)] \forall G: \operatorname{SimpleGraph}\left(V\right), [\operatorname{Nonempty}\left(V\right)] \forall X: \operatorname{Player}, \operatorname{domaticGameNumber}\left(G, X\right) = \max \{k \in \mathbb{N} \mid 0 < k \land k \le \operatorname{Fintype.card}\left(V\right) \land \operatorname{WinsFromStart}\left(G, X, \operatorname{Fin}\left(k\right)\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.domaticGameNumber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Lean takes the maximum of the finite set obtained by filtering the range from zero through the vertex count for positive winning sizes. One color always wins. Each closed neighborhood in a winning full coloring contains a distinct vertex for each color, so the vertex count bounds every winning palette size. The theorem domaticGameNumber_wins supplies a positive winning maximum, and le_domaticGameNumber compares any positive winning palette to that maximum.

**Theorem 1.7 (Transfer across starters).**

$$\forall V: \operatorname{Type}, [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Fintype}\left(V\right)] \forall G: \operatorname{SimpleGraph}\left(V\right), [\operatorname{Nonempty}\left(V\right)] \forall k: \mathbb{N}, 0 < k \Rightarrow \forall X: \operatorname{Player}, \operatorname{WinsFromStart}\left(G, X, \operatorname{Fin}\left(k + 1\right)\right) \Rightarrow \operatorname{WinsFromStart}\left(G, \operatorname{Player.other}\left(X\right), \operatorname{Fin}\left(k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sean English, London Swan (2026). *On the Domatic Game*. DOI: [10.48550/arXiv.2603.13522](https://doi.org/10.48550/arXiv.2603.13522). URL: <https://arxiv.org/abs/2603.13522v1>.

*Commentary.*

In an auxiliary game with one extra color, relabel Alice's opening color to the extra color when she starts. When Bob starts, use a legal opening in the extra color. The real game starts with the player now due in the auxiliary game. Its blank vertices are the auxiliary blanks together with one special vertex, which carries the extra color in the auxiliary game.

Follow auxiliary Alice's vertex, copying its color when retained. When she uses the extra color, play the fixed real color 0 in Fin k, which exists because k is positive. Copy Bob's move away from the special vertex. If he colors it while auxiliary play is still active, give a fresh auxiliary blank the extra color and designate it special. Every retained auxiliary color class stays inside the corresponding real color class. At the end of auxiliary play, only the special vertex remains blank in the real game. The final assignment preserves the witnesses.

**Theorem 1.8 (The starter difference is at most one).**

$$\forall V: \operatorname{Type}, [\operatorname{DecidableEq}\left(V\right)] [\operatorname{Fintype}\left(V\right)] \forall G: \operatorname{SimpleGraph}\left(V\right), [\operatorname{Nonempty}\left(V\right)] \operatorname{Nat.dist}\left(\operatorname{domaticGameNumber}\left(G, \operatorname{Player.alice}\right), \operatorname{domaticGameNumber}\left(G, \operatorname{Player.bob}\right)\right) \le 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.conjecture_3_8` (`✓ std3`). ∎

*Resolves.* `Problems/english-swan-domatic-game-starter` (proved) by `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.conjecture_3_8`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"english-swan-domatic-game-starter","declaration_gid":"D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.conjecture_3_8","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sean English, London Swan (2026). *On the Domatic Game*. DOI: [10.48550/arXiv.2603.13522](https://doi.org/10.48550/arXiv.2603.13522). URL: <https://arxiv.org/abs/2603.13522v1>.

*Commentary.*

English and Swan state Conjecture 3.8 in Section 3.2, page 12 of arXiv:2603.13522v1, “For all graphs $G$, $\left|\operatorname{dom}_{g}(G, A) - \operatorname{dom}_{g}(G, B)\right| \le 1$.”

Lean uses nonempty finite simple graphs. The paper's A and B are Player.alice and Player.bob. Palette sizes are represented by Fin k and the two maxima by domaticGameNumber. Nat.dist is the absolute difference of those natural numbers.

Apply the transfer to the maximum for each starter if it is at least two. When the maximum is one, the other starter already wins with one color. The two one-sided bounds give the displayed distance inequality.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.Board`
- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.Player`
- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.Wins`
- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.WinsFromStart`
- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.conjecture_3_8`
- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.domaticGameNumber`
- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.other`
- Truth anchor: `D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic.transfer`
- Dependency: [D5/S3/Combinatorics/Graph/BalancedDoubleStars/ChuetSplitDomatic](../BalancedDoubleStars/ChuetSplitDomatic.md)
