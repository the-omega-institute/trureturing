# Sharp Five-Row Rounding Loss

## Abstract

Seven thirds is the sharp all-radius loss in the rectangular score model for a cover of at most five rows.

**Theorem 1.1 (The original-grid loss at every radius).**

$$\begin{aligned}\operatorname{Cover}\left(M, D\right) \land \operatorname{Radius}\left(r\right) \Rightarrow \operatorname{Reachable}\left(D\right) \land \exists x, \operatorname{MaxVertex}\left(x\right)\\\land U=\operatorname{Score}\left(x\right) \land 0 \le U-P \le \frac{7}{3}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding.rectangle_sharp_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let D and r be the natural distance and radius of a rectangle. A cover M consists of one to five feasible positive sets, and each feasible positive set contains a member of M. Reachable means the original sign family is nonempty. MaxVertex means an extreme point maximizing the score in the real mixed-group box. U is the score there and P is the best original-grid score.

Translate every mixed coordinate by its lower endpoint and translate the score by the reference row score at that corner. Divide each by two. Each transformed coordinate has integer endpoints. The original row scores at the lower corner have common parity, so the transformed row offsets are integers. A common denominator at most three before normalization gives denominator two, four or six for the fractional parts afterward.

At most four coordinates can be fractional. Nearest rounding suffices when the sum of the nearest integer distances is at most one. With three fractional coordinates and a greater sum, each row has one opposite corner to avoid. The available corners give a simultaneous normalized loss below one.

With four fractional coordinates all five rows are tight. Orient the coordinates toward the nearest integer. The signed sums of their fractional numerators have a common residue. For each corner record the rows that would lose more than seven sixths. An exact finite check rules out a selection of five rows that meets every one of those forbidden sets. A surviving corner therefore reaches the common normalized score threshold. Doubling and restoring the fixed groups transfers a score within seven thirds of U to the original grid.

**Theorem 1.2 (A rectangle attaining the loss).**

$$U=\frac{10}{3} \land P=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding.rectangle_loss_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take five axes with left margins all one, right margins (2,2,2,3,4), distance ten and radius five. The weights (1,1,1,2,3) have demand five. The five minimal positive sets are all three leaves with the weight-two axis, each pair of leaves with the weight-three axis, and the two heavier axes.

Write s for the sum of the leaves, d for the weight-two coordinate and e for the weight-three coordinate. The first and last scores sum to 2d. The three pair scores and the last score sum to 4e minus 2d. The leaves at five thirds and the heavier coordinates at ten thirds and five make every row score ten thirds, attaining the upper bound.

The compressed grid has nonnegative odd coordinates. A score at least three forces d to equal three and s to equal e. Each leaf must then be at most e minus three. Only e equal to five could allow a positive leaf, and then every odd leaf must equal one, contradicting s equal to five. The grid point with leaves three and both heavier coordinates five attains one.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding.rectangle_loss_attained`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding.rectangle_sharp_loss`
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEvenRadius](FiveRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowVertex](FiveRowVertex.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowEvenRadius](FourRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
