# Nonnegative record energy support from Laplace bounds

## Abstract

Laplace bounds on a spanning family force nonnegative support of a positive operator-valued functional.

**Theorem 1.1 (Support and finite-shift record norm bounds).**

Lean statement: `D5/S3/HilbertOperators/PositiveLaplaceSupport.positive_laplace_support`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/PositiveLaplaceSupport.positive_laplace_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The input is a positive unital real-linear map from continuous real functions on the compact symmetric energy interval with endpoints minus C and C, where C is nonnegative, to bounded complex-linear Hilbert-space operators. Its Laplace diagonal is bounded by the squared input norm for all nonnegative parameters on each vector in a family whose complex linear span is dense.

For each nonnegative function vanishing on nonnegative energies, continuity near zero and exponential domination make its diagonal vanish on the generating vectors. Positivity places these vectors in the operator kernel. The kernel is closed and linear, so it contains their dense span and the operator vanishes. Positive and negative parts extend the conclusion to signed continuous functions.

The Laplace operator can now be evaluated on the function obtained by clipping the input energy below at zero. For every Hilbert vector its squared-norm profile contribution is bounded below by the squared norm times exp of minus twice the parameter times C, and above by the squared norm. The lower bound is strictly positive on each nonzero vector for finite parameter.

The bounded quadratic shift construction in the coupled standing radiation experiment #2600 supplies the operator-valued functional, dense homogeneous records and diagonal inequalities. Construction and subsequential uniqueness of an actual terminal spectral measure are separate analytic questions.

## References

- Truth anchor: `D5/S3/HilbertOperators/PositiveLaplaceSupport.positive_laplace_support`
