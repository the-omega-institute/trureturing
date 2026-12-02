# Bernstein degree elevation

## Abstract

Hypergeometric degree elevation and exact falling-factorial moments for Bernstein coefficients.

**Definition 1.1 (Hypergeometric coefficient average).**

$$\forall n,d,k\in \mathbb{N},a:\mathbb{N}\to\mathbb{R},\operatorname{elevate}\left(n, d, a, k\right)=\frac{\sum_{i+j=k} \operatorname{choose}\left(n, i\right)\operatorname{choose}\left(d, j\right)\operatorname{a}\left(i\right)}{\operatorname{choose}\left(n+d, k\right)}$$

*Formalization.* `D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.elevate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

The sum runs over nonnegative integer pairs with i+j=k. The binomial coefficients vanish outside i≤n and j≤d. For k≤n+d the denominator is positive.

**Theorem 1.2 (Exact elevated coefficients).**

$$\forall n,d\in \mathbb{N},f:\mathbb{R}\to\mathbb{R},\operatorname{B}\left(n, f\right)=\operatorname{realization}\left(n+d, k \mapsto \operatorname{elevate}\left(n, d, i \mapsto \operatorname{f}\left(\frac{i}{n}\right), k\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.degree_elevation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

Write B(n,f) for the degree-n Bernstein polynomial and realization for the normalized Bernstein expansion of the given degree. Multiplying by the degree-d partition of unity makes each pair of basis factors contribute to index i+j. Collecting those terms gives the coefficient average.

**Theorem 1.3 (Mass and factorial moments).**

$$\forall n,d,k\in \mathbb{N},k\le n+d \land 2\le n+d \implies 
\operatorname{elevate}\left(n, d, i \mapsto 1, k\right)=1 \land \operatorname{elevate}\left(n, d, i \mapsto i, k\right)=\frac{nk}{n+d} \land 
\operatorname{elevate}\left(n, d, i \mapsto i(i-1), k\right)=\frac{n(n-1)k(k-1)}{(n+d)(n+d-1)}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.factorial_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

Vandermonde's identity gives the mass. In the moment with weight indexed by r, multiply the summand by choose(i,r), use choose(n,i) choose(i,r) = choose(n,r) choose(n−r,i−r), and shift the first index by r. The first and second falling-factorial moments here correspond to r=1 and r=2. Taking d=n gives the moments for a doubling.

## References

- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.degree_elevation`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.elevate`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinDegreeElevation.factorial_moments`
- Dependency: [D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionRefutation](OccilBernsteinCorrectionRefutation.md)
