# Peeling tridiagonal Jacobi minors

## Abstract

Increasing row and column selections give an exact recursion for oriented Jacobi minors.

**Definition 1.1 (Jacobi entries).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiEntry`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiEntry` (`✓ std3`).

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For natural row i and column j the entry is 1 + X at i = j, 1 at j = i + 1, X·C(b(i)) at i = j + 1, and zero otherwise. C embeds a real scalar as a constant polynomial. Edge h joins h − 1 and h, so the lower entry uses the larger endpoint i. This is the orientation in Zeng's equation (2.7).

**Definition 1.2 (Oriented finite minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Take the determinant of the submatrix on rows R and columns S, each an increasing embedding from Fin k into the natural numbers. The selected order is the increasing order and the size-zero determinant is one.

**Definition 1.3 (Consecutive index selection).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.intervalIndices`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.intervalIndices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The embedding from Fin n sends i to s + i.val, enumerating the half-open vertex interval [s, s + n).

**Definition 1.4 (Continuant from the left endpoint).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiContinuant`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiContinuant` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Write J(s,n) for the continuant with fixed weights b. Then J(s,0) = 1, J(s,1) = 1 + X, and J(s,n + 2) = (1 + X)·J(s + 1,n + 1) − X·C(b(s + 1))·J(s + 2,n).

**Theorem 1.5 (Consecutive principal minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Using intervalIndices(s,n) for both selections gives J(s,n) for every s and n. The adjacent transposition in the expansion contributes the minus sign in the continuant recurrence.

**Theorem 1.6 (Forced upper entry).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Let x = R(0) and y = S(0) for selections of size k + 1. If x < y and y = x + 1, the minor is the minor on the two tails formed by removing the first row and column. If x < y and y > x + 1, it is zero. The surviving entry is 1 and its (0,0) cofactor has positive sign.

**Theorem 1.7 (Forced lower entry).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

With the same x and y, suppose y < x. If x = y + 1, the minor is X·C(b(x)) times the minor on the two tails. If x > y + 1, it is zero. The lower edge factor uses row x and its (0,0) cofactor has positive sign.

**Theorem 1.8 (Common initial interval).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Suppose q + m = k and the first q values of both selections are s, …, s + q − 1. If every row in the suffix exceeds s + q, or every column in the suffix exceeds s + q, one off-diagonal block vanishes. The minor is J(s,q) times the minor of the remaining size-m selections, with their original order. The gap condition also holds when m is zero.

**Definition 1.9 (Length of the common initial interval).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.commonInitialLength`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.commonInitialLength` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Take the smallest q such that q = k or at position q at least one selection differs from s + q. This includes the value zero when the first positions fail to match s.

**Definition 1.10 (Recursive evaluation of a minor).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiPeel`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiPeel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

The value at size zero is one. At nonzero size use the forced upper or lower branch when x and y differ, including the zero gap branches. When x = y, take the maximal common initial interval at x, multiply by its continuant, and recurse on the two suffixes. The common interval has positive length in this branch.

**Theorem 1.11 (Exact peeling for every selection).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_eq_peel`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_eq_peel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For any real edge weights and every size k, the oriented determinant equals jacobiPeel. The forced-entry and common-interval formulas apply recursively on strictly smaller selections.

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.commonInitialLength`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.intervalIndices`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiContinuant`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiEntry`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_eq_peel`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_interval`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_interval`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_lower`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiMinor_peel_upper`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/MinorPeeling.jacobiPeel`
