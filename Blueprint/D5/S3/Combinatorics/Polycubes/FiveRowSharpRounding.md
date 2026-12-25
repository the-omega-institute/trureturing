# Sharp Five-Row Rounding Loss

## Abstract

Seven thirds bounds the rectangular score loss at every radius for a cover of at most five rows.

**Theorem 1.1 (The original-grid loss at every radius).**

$$\begin{aligned}\operatorname{Cover}\left(M, D\right) \land \operatorname{Radius}\left(r\right) \Rightarrow \operatorname{Reachable}\left(D\right) \land \exists x, \operatorname{MaxVertex}\left(x\right)\\\land U=\operatorname{Score}\left(x\right) \land 0 \le U-P \le \frac{7}{3}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding.rectangle_sharp_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let D and r be the natural distance and radius of a rectangle. A cover M consists of one to five feasible positive sets, and each feasible positive set contains a member of M. Reachable means the original sign family is nonempty. MaxVertex means an extreme point maximizing the score in the real mixed-group box. U is the score there and P is the best original-grid score.

Translate every mixed coordinate by its lower endpoint and translate the score by the reference row score at that corner. Divide each by two. Each transformed coordinate has integer endpoints. The original row scores at the lower corner have common parity, so the transformed row offsets are integers. A common denominator at most three before normalization gives denominator two, four or six for the fractional parts afterward.

At most four coordinates can be fractional. Nearest rounding suffices when the sum of the nearest integer distances is at most one. With three fractional coordinates and a greater sum, each row has one opposite corner to avoid. The available corners give a simultaneous normalized loss below one.

With four fractional coordinates all five rows are tight. Orient the coordinates from their nearest integers toward the fractional point. The signed sums of their fractional numerators have a common residue. For each corner record the rows that would lose more than seven sixths. An exact finite check rules out a selection of at most five rows that meets every one of those forbidden sets. A surviving corner therefore reaches the common normalized score threshold. Doubling and restoring the fixed groups transfers a score within seven thirds of U to the original grid.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FiveRowSharpRounding.rectangle_sharp_loss`
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowEvenRadius](FiveRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FiveRowVertex](FiveRowVertex.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/FourRowEvenRadius](FourRowEvenRadius.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](MembershipParityFill.md)
