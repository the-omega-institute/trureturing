# Distances and corners in products of four-cycles

## Abstract

Gray coordinates separate a choice of corner from membership in the middle box.

**Definition 1.1 (The two binary words).**

$$\forall (I: \operatorname{Type}) (x: I \to \operatorname{Fin}\left(4\right)), \operatorname{gray}\left(x\right) = (\operatorname{g}\left(x\right), \operatorname{d}\left(x\right))$$

*Formalization.* `D5/S0/FiniteGeometry/QuaternaryGrayCorners.gray` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On any index set I, write each digit as 2g+p with g and p bits. The second word d is the exclusive disjunction of g and p. In cyclic order the two-bit labels are 00, 01, 11, 10. Taking the exclusive disjunction of g and d recovers p, giving a bijection.

**Definition 1.2 (Length along the cycles).**

$$\forall (I: \operatorname{Type}) [\operatorname{Fintype}\left(I\right)] (x: I \to \operatorname{Fin}\left(4\right)) (y: I \to \operatorname{Fin}\left(4\right)), \operatorname{L}\left(x, y\right) = \sum_{i \in I} \operatorname{min}\left(\lvert x_{i} - y_{i} \rvert, 4 - \lvert x_{i} - y_{i} \rvert\right)$$

*Formalization.* `D5/S0/FiniteGeometry/QuaternaryGrayCorners.lee` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite I, take the absolute difference of the integer representatives on each axis. The two paths around that cycle have lengths equal to the difference and its complement to four.

**Definition 1.3 (A simultaneous quarter turn).**

$$\forall (I: \operatorname{Type}) (x: I \to \operatorname{Fin}\left(4\right)), \operatorname{turn}\left(x\right) = \operatorname{mod}\left(x + 3, 4\right)$$

*Formalization.* `D5/S0/FiniteGeometry/QuaternaryGrayCorners.turn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add three modulo four in every coordinate, so that zero moves to three.

**Theorem 1.4 (Lee distance as two Hamming distances).**

$$\forall (I: \operatorname{Type}) [\operatorname{Fintype}\left(I\right)] (x: I \to \operatorname{Fin}\left(4\right)) (y: I \to \operatorname{Fin}\left(4\right)), \operatorname{L}\left(x, y\right) = \operatorname{H}\left(\operatorname{g}\left(x\right), \operatorname{g}\left(y\right)\right) + \operatorname{H}\left(\operatorname{d}\left(x\right), \operatorname{d}\left(y\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/QuaternaryGrayCorners.gray_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two words on a finite set I, H counts the positions where its arguments differ. Equal digits contribute zero, cyclic neighbors contribute one, and opposite digits contribute two. Summation over I separates the two binary contributions.

**Theorem 1.5 (The turn in binary coordinates).**

$$\forall (I: \operatorname{Type}) (x: I \to \operatorname{Fin}\left(4\right)), \operatorname{gray}\left(\operatorname{turn}\left(x\right)\right) = (\neg \operatorname{d}\left(x\right), \operatorname{g}\left(x\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/QuaternaryGrayCorners.gray_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each coordinate the old high bit becomes the new discrepancy, and the complement of the old discrepancy becomes the new high bit.

**Theorem 1.6 (The image of the diagonal).**

$$\forall (I: \operatorname{Type}) (x: I \to \operatorname{Fin}\left(4\right)), \begin{aligned}(\forall [\operatorname{Fintype}\left(I\right)] (y: I \to \operatorname{Fin}\left(4\right)), \operatorname{L}\left(\operatorname{turn}\left(x\right), \operatorname{turn}\left(y\right)\right) = \operatorname{L}\left(x, y\right)) \land\\((\forall i: I, 2 \leq \operatorname{turn}\left(x\right)_{i}) \iff (\forall i: I, \operatorname{g}\left(x\right)_{i} = \operatorname{p}\left(x\right)_{i}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/QuaternaryGrayCorners.turn_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any index type I, all turned digits are at least two exactly when the two original bits agree at every index. When I is finite, complementing both arguments preserves their Hamming distance and exchanging the two distances preserves the sum.

**Theorem 1.7 (One point for each orientation).**

$$\forall (I: \operatorname{Type}) (x: I \to \operatorname{Fin}\left(4\right)) (s: I \to \operatorname{Bool}), ((\forall i: I, 1 \leq x_{i} \leq 2) \land \operatorname{g}\left(x\right) = s) \iff \forall i: I, x_{i} = 1 + s_{i}$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/QuaternaryGrayCorners.middle_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose any binary word s on I, interpreting each bit as zero or one. The middle box allows digits one and two. Within this pair the high bit specifies the digit uniquely. This also holds on an empty or infinite index set.

## References

- Truth anchor: `D5/S0/FiniteGeometry/QuaternaryGrayCorners.gray`
- Truth anchor: `D5/S0/FiniteGeometry/QuaternaryGrayCorners.gray_distance`
- Truth anchor: `D5/S0/FiniteGeometry/QuaternaryGrayCorners.gray_turn`
- Truth anchor: `D5/S0/FiniteGeometry/QuaternaryGrayCorners.lee`
- Truth anchor: `D5/S0/FiniteGeometry/QuaternaryGrayCorners.middle_corner`
- Truth anchor: `D5/S0/FiniteGeometry/QuaternaryGrayCorners.turn`
- Truth anchor: `D5/S0/FiniteGeometry/QuaternaryGrayCorners.turn_geometry`
