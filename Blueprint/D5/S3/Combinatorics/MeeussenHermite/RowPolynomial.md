# Meeussen’s first beta column

## Abstract

The polynomial representing the labelled ideal count has the exact normalized coefficients of (3.1). The inverse transform (3.4) cancels every nonempty forced skeleton, leaving the physicists Hermite recurrence.

**Definition 1.1 (Forward free quadratic product).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.quadraticProduct`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.quadraticProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Multiply X²+X-2(b+i) for 0 ≤ i < q.

**Definition 1.2 (Normalized skeleton polynomial).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowTerm`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowTerm` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For a skeleton of size p on t active axes with b forced quadratic nodes, the term is (2^p m descending p / t!) times the descending Pochhammer polynomial in X of length t times the free quadratic product of length m-p.

**Theorem 1.3 (Evaluation of a skeleton term).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowTerm_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowTerm_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

At each nonnegative axis count r, the term evaluates to 2^m m! choose(r,t) choose(choose(r+1,2)-b,m-p). The r<t case is zero by the descending Pochhammer factor.

**Definition 1.4 (Normalized row polynomial).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Sum the normalized contribution over t from zero through m and the full-support labelled skeletons of size at most m.

**Theorem 1.5 (Exact polynomial for the actual count).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial_eval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

At every natural r the polynomial evaluates to 2^m m! times the actual finite ideal count A_m(r).

**Theorem 1.6 (Degree bound).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Its degree is at most 2m. A skeleton of size p and support t contributes degree at most 2m-2p+t.

**Definition 1.7 (Literal alpha coefficients).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.alpha`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.alpha` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The coefficient of X^(2m-z) in the normalized row polynomial for z≤2m, and zero for z>2m, as in (3.1).

**Definition 1.8 (Literal first beta column).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.beta`

*Formalization.* `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.beta` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Equation (3.4) at y=0 gives the sum over m=0,…,n of (-1)^(m+n) choose(n,m) alpha(m,n).

**Theorem 1.9 (Recurrence for the actual beta column).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.beta_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.beta_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

Reflect the normalized polynomial at degree 2m. A nonempty skeleton contributes an extra deficit 2p-t with t<p. Every contribution to beta(n) then has difference order strictly below n, even in rows m<p because the falling factorial vanishes. Only the empty skeleton survives. Consequently beta(0)=beta(1)=1 and beta(n+2)=beta(n+1)-2(n+1)beta(n).

**Theorem 1.10 (Meeussen Conjecture 3.3).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.result` (`✓ std3`). ∎

*Resolves.* `Problems/govindarajan-2012-meeussen-hermite-column` (proved) by `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"govindarajan-2012-meeussen-hermite-column","declaration_gid":"D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

For every natural n including zero, the literal beta(n,0) equals H_n(1/2), where H is the physicists Hermite polynomial with H_0=1, H_1=2X. The inverse transform leaves the empty-skeleton top difference, whose recurrence and initial values agree with the finite coefficient formula for HermiteSignedMode.physicistsHermite.

**Theorem 1.11 (All source alpha boundaries).**

Lean statement: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.alpha_boundaries`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.alpha_boundaries` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Suresh Govindarajan (2012). *Notes on higher-dimensional partitions*. DOI: [10.1016/j.jcta.2012.11.005](https://doi.org/10.1016/j.jcta.2012.11.005). URL: <https://arxiv.org/abs/1203.4419v1>.

*Commentary.*

The leading coefficient alpha(m,0) is one. The row is zero-extended for z>2m. For m>0 the constant coefficient alpha(m,2m) is zero, since there are no extras on zero axes.

## References

- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.alpha`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.alpha_boundaries`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.beta`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.beta_recurrence`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.quadraticProduct`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.result`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial_degree`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowPolynomial_eval`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowTerm`
- Truth anchor: `D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.rowTerm_eval`
- Dependency: [D5/S3/Combinatorics/MeeussenHermite/CoefficientDifferences](CoefficientDifferences.md)
- Dependency: [D5/S3/Combinatorics/MeeussenHermite/LabelledCount](LabelledCount.md)
