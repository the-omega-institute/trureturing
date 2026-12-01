# Deficit coefficients and Hermite differences

## Abstract

Forward differences of the reversed free-quadratic products vanish strictly above the coefficient deficit. The top differences satisfy the physicists Hermite recurrence.

**Definition 1.1 (Reversed free quadratic product).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.reciprocalProduct`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.reciprocalProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For exclusions b and length q, multiply 1+X-2(b+i)X² for i from zero through q-1. The empty product is one.

**Definition 1.2 (Coefficient of a deficit).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The coefficient of X^d in the reversed product of length q.

**Theorem 1.3 (Constant term).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Every reversed free-quadratic product has constant coefficient one.

**Theorem 1.4 (Difference order bound).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit_diff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit_diff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For all b,d,k,x, if d<k then the k-th forward difference of q ↦ deficit(b,d,q), evaluated at x, is zero. Multiplying by the next quadratic factor gives the coefficient recurrence, and the discrete product rule controls the increasing affine factor.

**Definition 1.5 (Top forward difference).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The d-th forward difference of the deficit-d sequence at zero.

**Theorem 1.6 (Top recurrence).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For each b, the top differences satisfy h_(d+2)=h_(d+1)-2(d+1)h_d. Their values do not depend on the starting point of the difference.

**Definition 1.7 (Physicists Hermite normalization).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.physicistsHermite`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.physicistsHermite` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The rational polynomials start with H_0=1 and H_1=2X, and satisfy H_(n+2)=2X H_(n+1)-2(n+1)H_n.

**Theorem 1.8 (Hermite values).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference_hermite`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference_hermite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For every b,n the top difference equals H_n(1/2), using both initial values and the recurrence.

**Theorem 1.9 (Falling-factorial cancellation).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.shifted_deficit_diff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.shifted_deficit_diff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For p+d<n the nth forward difference at zero of m ↦ (m descending p) deficit(b,d,m-p) is zero. The Gregory-Newton expansion of the deficit truncates at d. Multiplying by the descending factorial shifts each binomial-basis term into degree at most p+d. The factor is zero when m<p.

## References

- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit_diff_zero`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.deficit_zero`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.physicistsHermite`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.reciprocalProduct`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.shifted_deficit_diff_zero`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference_hermite`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences.topDifference_step`
