# Density of irrational terminating positions in additive Euclid

## Abstract

Hida's irrational terminating positions are Euclidean dense in the initial domain.

**Theorem 1.1 (Every Euclidean neighborhood meets the irrational terminating set).**

$$\forall p \in \mathbb{R}^{2},\; p \in D \Rightarrow \left(\forall e \in \mathbb{R},\; 0 < e \Rightarrow \left(\exists q \in \mathbb{R}^{2},\; q \in A \land \left(d_{2}\right)\left(p, q\right) < e\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.result` (`✓ std3`). ∎

*Resolves.* `Problems/hida-2026-additive-euclid-terminating-density` (proved) by `D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hida-2026-additive-euclid-terminating-density","declaration_gid":"D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Takanori Hida (2026). *An Additive Variant of the Game Euclid*. DOI: [10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166). URL: <https://math.colgate.edu/~integers/aag5/aag5.pdf>.

*Commentary.*

Section 4, p. 19 asks whether the irrational terminating set is dense in the initial domain. Here D is the set of pairs (x, y) with 0 ≤ y ≤ x < 1. The set A consists of points in D whose grouped orbit reaches second coordinate zero after some natural number of steps, with zero steps allowed, and outside the image of the rational pairs. By the grouped recurrence in Theorem 3's proof, these starts terminate under every play that continues while a move is available. The distance d₂ is the square root of the sum of squared coordinate differences, implemented with WithLp.toLp 2.

A short move toward (1/2, 1/4) stays inside the original ball and makes all three domain inequalities strict. The strict conditions and the ball are open, so they admit a rational pair. Multiplying its two coordinates by a common denominator gives integer numerators. At a positive second coordinate, the grouped step preserves the grid and replaces the second numerator by a strictly smaller nonnegative one.

At a terminal point (t₀, 0), vary t in (t, 0). Invert a branch with digit k by sending (u, v) to (1 + v − ku, u). Near the reference parameter the predecessor stays strictly interior and its remainder equals v. The condition 0 ≤ v < u guarantees that its ceiling digit is k, even when v is zero. Induction on the second numerator gives a continuous curve through the rational start whose grouped iterates reach (t, 0).

Continuity keeps nearby curve points in the original ball. Choose an irrational parameter t there. The grouped step sends rational pairs to rational pairs, so a rational starting pair could never reach (t, 0).

## References

- Truth anchor: `D5/S3/Analysis/MeasureTheory/HidaTerminatingDensity.result`
- Dependency: [D5/S3/Analysis/MeasureTheory/HidaTerminatingMeasure](HidaTerminatingMeasure.md)
