# Strong convergence of monotone positive contractions

## Abstract

Increasing positive contractions have a strong Loewner supremum and a diagonal error bound.

**Theorem 1.1 (Strong limit and Loewner supremum).**

Lean statement: `D5/S3/HilbertOperators/MonotonePositiveOperator.exists_strong_lub`

*Proof.* Machine-checked in Lean as `D5/S3/HilbertOperators/MonotonePositiveOperator.exists_strong_lub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An increasing net of bounded operators between zero and the identity in Loewner order is indexed by an inhabited directed preorder. On a complex Hilbert space it has a strong pointwise limit in the same order interval. The limit is the least upper bound of the net, and its real diagonal on each vector is the supremum of the corresponding scalar diagonals.

A positive contraction squares below itself. Apply this inequality to differences of comparable members of the net and use directedness to compare arbitrary sufficiently late indices through a common upper index. Scalar monotone convergence makes the vector net Cauchy. The pointwise limits form one bounded linear operator. Passing the order inequalities to the limit gives the supremum property and bounds the squared vector error by the remaining scalar diagonal.

The in-progress four-standing outer-center result uses the theorem for its increasing discounted inverse operators. Construction of that family and identification of the two-moment spatial projection are analytic inputs and consequences of the particular radiation model. [Four-standing outer-center research issue](https://github.com/the-omega-institute/trureturing-experiments/issues/2694)

## References

- Truth anchor: `D5/S3/HilbertOperators/MonotonePositiveOperator.exists_strong_lub`
