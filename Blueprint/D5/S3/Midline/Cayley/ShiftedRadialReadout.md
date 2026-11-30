# Shifted Cayley Radial Readouts

## Abstract

Paired shifted Cayley radial readouts and their exceptional fibre.

**Theorem 1.1 (The exceptional fibre is the only source of ambiguity).**

$$\begin{gathered}A>0, B>0, d\neq 0:\\{}\operatorname{r}\left(u, A\right) = \operatorname{r}\left(v, B\right) \land \operatorname{r}\left(u - d, A\right) = \operatorname{r}\left(v - d, B\right)\\{}\Leftrightarrow (u = v \land A = B) \lor (A + u^{2} - d \cdot u = 0 \land B + v^{2} - d \cdot v = 0)\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/Midline/Cayley/ShiftedRadialReadout.same_shifted_readings_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real coordinates u and v, positive scales A and B, and a nonzero real shift d, write r(u, A) = u / (A + u squared). The paired observation uses r(u, A) and r(u - d, A).

Clearing denominators in the two differences between reports gives a linear system for u - v and A - B. The determinant is $d \cdot (B + v^{2} - d \cdot v)$. A nonsingular system and equal reports force equality in both coordinates.

On the singular fibre the readings are 1/d and -1/d. They determine that fibre exactly, including the reverse implication.

## References

- Truth anchor: `D5/S3/Midline/Cayley/ShiftedRadialReadout.same_shifted_readings_iff`
