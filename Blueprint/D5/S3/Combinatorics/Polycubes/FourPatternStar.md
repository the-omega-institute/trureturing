# Real and Grid Scores of a Star

## Abstract

Exact scores of a four-group star with a singleton center.

**Theorem 1.1 (The star at every natural radius).**

$$\begin{aligned}\operatorname{Star}\left(n\right) \Rightarrow \operatorname{Scores}\left(r, n, u, g\right)\\\land (u-g=\frac{3}{2} \Leftrightarrow \operatorname{Sharp}\left(r, n\right))\\\land (\neg \operatorname{Sharp}\left(r, n\right) \Rightarrow u\le g+1)\\\land (\operatorname{Even}\left(r\right) \Rightarrow u-g=\operatorname{EvenGap}\left(r\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/FourPatternStar.star_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The positive groups in the four rows are {0,1}, {0,2}, {0,3}, {1,2,3}. The center has one axis and the three leaf multiplicities are positive. Repeated incidence columns must be comparable, so at most one leaf can repeat. Let e be r modulo two, n the largest leaf multiplicity, L = ne, and m the integer part of r/2. Each group of size s has interval from se to sr and its legal grid has step two.

The real value u is the smaller of r/2 and r minus L. If 2L exceeds r, the grid value g is r minus L. Otherwise g is m minus the residue of m minus L minus 3e modulo two. Scores means the two optima are attained and every feasible point has minimum row score at most the corresponding value. The sharp case requires odd r, every group of size at most r/2, and m of parity opposite to the sum of the four multiplicities. EvenGap(r) is m modulo two.

The sum of the four rows is twice the central coordinate. Averaging the two pairs that omit the largest leaf bounds the optimum by the center minus that leaf. If 2L is at most r, the real witness has center r and three leaves r/2. The integer witness takes the largest leaf at r minus g and the other leaves at the smallest values of parity e at least g. Grid row parity and the sum bound give the matching upper bound. If 2L exceeds r, the largest leaf stays at L and the other leaves can be chosen between r minus L and L. At radii zero and one all group intervals collapse.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/FourPatternStar.star_formula`
- Dependency: [D5/S3/Combinatorics/Polycubes/FourPatternIncidence](FourPatternIncidence.md)
