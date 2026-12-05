# Nonnegative interval Pfaffian coefficients

## Abstract

Nonnegative interval Pfaffian coefficients.

**Theorem 1.1 (Nonnegative interval Pfaffian coefficients).**

$$0 \le Coefficient\left(IntervalPfaffian\left(n\right), d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial.coeff_nonneg` (`✓ std3`). ∎

*Citation.* William Johnson (2026). *Pfaffian Positivity for Convex Kernels and Optimal Matching Bounds*. DOI: [10.48550/arXiv.2610.24371](https://doi.org/10.48550/arXiv.2610.24371). URL: <https://arxiv.org/abs/2610.24371v1>.

*Commentary.*

Variables correspond to intervals with endpoints 1 ≤ p < q ≤ n. Each upper entry is the sum of variables for intervals that contain both indices. For each natural board size n and each finitely supported exponent vector d on its intervals, the signed sum has a nonnegative integer coefficient at d.

## References

- Truth anchor: `D5/S3/Combinatorics/PerfectMatchings/IntervalPfaffianPolynomial.coeff_nonneg`
