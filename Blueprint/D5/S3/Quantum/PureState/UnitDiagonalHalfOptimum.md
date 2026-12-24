# Why the balanced optimum is one half

## Abstract

A unit-diagonal matrix that dominates a real diagonal matrix trades the mean of that diagonal against its mean off-diagonal entry, and the balanced optimum is one half in every dimension.

Throughout, the index set is finite with d ≥ 2 elements, C is a complex matrix with every diagonal entry equal to one, and p is a real vector, with no sign condition, whose diagonal matrix diag(p) is at most C in the Loewner order: C − diag(p) is positive semidefinite. This makes C Hermitian. Write p̄ for the mean of p, v(C) for the mean off-diagonal entry, I for the identity and J for the matrix with every entry one. The condition d ≥ 2 is needed for off-diagonal entries to exist, and without the unit diagonal the bounds fail: 2J + I dominates the identity while its off-diagonal mean is two.

**Definition 1.1 (The mean off-diagonal entry).**

$$v\left(C\right) = \frac{1}{d(d-1)}\sum_{i \neq j} \Re C_{i j}$$

*Formalization.* `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.offDiagonalMean` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The definition averages real parts over the ordered pairs i ≠ j. The first clause of the next theorem shows that, under the standing hypotheses, this real number is the complex average itself.

**Theorem 1.2 (Two linear bounds).**

$$\begin{aligned}(\forall i, C_{i i}=1) \land 0 \le C-\operatorname{diag}\left(p\right) \Rightarrow\\\frac{1}{d(d-1)}\sum_{i \neq j} C_{i j}=v\left(C\right) \land\\-\frac{1-\overline{p}}{d-1} \le v\left(C\right) \le 1-\overline{p}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.offDiagonalMean_range` (`✓ std3`). ∎

*Citation.* Yuan Feng; Shengyu Zhang; Runyao Duan; Mingsheng Ying (2002). *Lower bound on inconclusive probability of unambiguous discrimination*. DOI: [10.1103/PhysRevA.66.062313](https://doi.org/10.1103/PhysRevA.66.062313). URL: <https://doi.org/10.1103/PhysRevA.66.062313>.

*Commentary.*

Hermitian symmetry pairs the entry at (i,j) with its conjugate at (j,i), so the imaginary parts cancel. The quadratic form of C − diag(p) at the all-ones vector equals d(1 − p̄) + d(d − 1)v(C); its nonnegativity is the lower bound.

For the upper bound, each two-by-two principal minor gives |Cᵢⱼ|² ≤ (1 − pᵢ)(1 − pⱼ). Summing over i ≠ j, the right side equals d(d − 1)(1 − p̄)² minus the sum of (pᵢ − p̄)². Expanding |Cᵢⱼ − t|² then yields, for every real t, the master inequality: the mean of |Cᵢⱼ − t|² over i ≠ j, plus the sum of (pᵢ − p̄)² divided by d(d − 1), is at most (1 − p̄)² − 2t v(C) + t². At t = v(C) it says v(C)² ≤ (1 − p̄)², and 1 − p̄ is nonnegative because it averages the diagonal entries of C − diag(p). The two bounds together imply p̄ ≤ 1.

The upper bound is known for Gram matrices of independent unit vectors and p ≥ 0. Zhang, Feng, Sun and Ying (Phys. Rev. A 64, 062103, 2001) bound the mean success probability by one minus the mean modulus of the overlaps, and Feng, Zhang, Duan and Ying (Phys. Rev. A 66, 062313, 2002, equation (14)) by one minus their root mean square. Both are stronger than the real-part form stated here, because v(C) is at most the mean modulus. Zhang, Feng and Ying, arXiv:quant-ph/0410073, Theorem 3, treat mixed states, and Bera, Qureshi, Siddiqui and Pati, arXiv:1503.02990, equation (13), use the 2001 bound for interference. The master inequality at t = 0 contains the root-mean-square form. The form here assumes neither p ≥ 0 nor that C is positive semidefinite.

**Theorem 1.3 (Rigidity on the upper edge).**

$$\begin{aligned}(\forall i, C_{i i}=1) \land 0 \le C-\operatorname{diag}\left(p\right) \Rightarrow\\(v\left(C\right)=1-\overline{p} \iff C=\overline{p}\,I+(1-\overline{p})\,J \land \forall i, p_{i}=\overline{p})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.offDiagonalMean_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yuan Feng; Shengyu Zhang; Runyao Duan; Mingsheng Ying (2002). *Lower bound on inconclusive probability of unambiguous discrimination*. DOI: [10.1103/PhysRevA.66.062313](https://doi.org/10.1103/PhysRevA.66.062313). URL: <https://doi.org/10.1103/PhysRevA.66.062313>.

*Commentary.*

Put t = 1 − p̄ in the master inequality. If v(C) = 1 − p̄, its right side is zero, so both nonnegative terms on the left vanish: every off-diagonal entry equals 1 − p̄ and every pᵢ equals p̄. The converse is the direct computation of the off-diagonal mean. Feng, Zhang, Duan and Ying (2002, equations (15) to (18)) give the attainment condition of the root-mean-square bound: for equal priors, equal moduli of all overlaps. The present statement fixes the entries themselves, because v(C) uses real parts, and it also forces every pᵢ to be equal.

**Theorem 1.4 (The balanced optimum and its unique optimizer).**

$$\begin{aligned}(\forall C, \forall p, (\forall i, C_{i i}=1) \land 0 \le C-\operatorname{diag}\left(p\right) \Rightarrow\\\min(\overline{p}, v\left(C\right)) \le \frac{1}{2} \land (\min(\overline{p}, v\left(C\right))=\frac{1}{2} \iff C=\frac{1}{2}(I+J) \land \forall i, p_{i}=\frac{1}{2})) \land\\0 \le \frac{1}{2}(I+J) \land \forall i, (\frac{1}{2}(I+J))_{i i}=1 \land 0 \le \frac{1}{2}(I+J)-\frac{1}{2}\,I\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.half_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yuan Feng; Shengyu Zhang; Runyao Duan; Mingsheng Ying (2002). *Lower bound on inconclusive probability of unambiguous discrimination*. DOI: [10.1103/PhysRevA.66.062313](https://doi.org/10.1103/PhysRevA.66.062313). URL: <https://doi.org/10.1103/PhysRevA.66.062313>.

*Commentary.*

The upper bound reads p̄ + v(C) ≤ 1, so the smaller of the two is at most one half. Equality forces p̄ = v(C) = 1/2, and rigidity then leaves the single pair C = (I + J)/2 and pᵢ = 1/2. This pair is admissible because its slack is J/2, a positive multiple of a rank-one projection. Its matrix is positive semidefinite and its vector is nonnegative, so one half is also the maximum, with the same unique optimizer, over positive semidefinite C and p ≥ 0. The three-dimensional example of Feng, Zhang, Duan and Ying (2002) has all overlaps equal to 1/2 and inconclusive probability 1/2; it is the case d = 3 of this optimizer.

For a Gram matrix C of unit vectors, the criterion diag(p) ≤ C with p ≥ 0 describes the success probabilities of zero-error identification with an inconclusive outcome (Duan and Guo, Phys. Rev. Lett. 80, 4999, 1998, Theorem 4). That operational reading is cited, not proved here.

**Theorem 1.5 (Stability).**

$$\begin{aligned}(\forall i, C_{i i}=1) \land 0 \le C-\operatorname{diag}\left(p\right) \land s \le 1 \land s-\varepsilon \le \overline{p} \land 1-s-\varepsilon \le v\left(C\right) \Rightarrow\\\frac{1}{d(d-1)}\sum_{i \neq j} \lvert C_{i j}-(1-s)\rvert^{2}+\frac{1}{d(d-1)}\sum_{i} (p_{i}-\overline{p})^{2} \le 4(1-s)\varepsilon+\varepsilon^{2}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.deviation_le_of_near_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put t = 1 − s ≥ 0 in the master inequality. The hypotheses give 0 ≤ 1 − p̄ ≤ t + ε and v(C) ≥ t − ε, so the right side is at most (t + ε)² − 2t(t − ε) + t² = 4tε + ε². The hypotheses also force ε ≥ 0, since p̄ + v(C) ≤ 1. The condition s ≤ 1 cannot be dropped from this formula: C = I, pᵢ = 1, s = 2 and ε = 1 satisfy the other hypotheses, but the left side is 1 and the right side is −3.

For s = 1/2 the hypotheses are p̄ ≥ 1/2 − ε and v(C) ≥ 1/2 − ε, and the bound is 2ε + ε²: a pair that is nearly balanced-optimal is close, in mean square, to the optimizer (I + J)/2. The average runs over i ≠ j. Including the diagonal positions in the distance to the constant 1/2 would add 1/(4d) even at the optimizer itself.

## References

- Truth anchor: `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.deviation_le_of_near_edge`
- Truth anchor: `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.half_optimum`
- Truth anchor: `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.offDiagonalMean`
- Truth anchor: `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.offDiagonalMean_eq_iff`
- Truth anchor: `D5/S3/Quantum/PureState/UnitDiagonalHalfOptimum.offDiagonalMean_range`
- Dependency: [D5/S3/Quantum/Matrix/CartesianVariance](../Matrix/CartesianVariance.md)
