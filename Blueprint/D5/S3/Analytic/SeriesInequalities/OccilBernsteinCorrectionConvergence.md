# Bernstein correction convergence and quartic obstructions

## Abstract

Uniform convergence from below for the attained-maximum correction and a quartic obstruction to the midpoint bound and dyadic increase.

**Theorem 1.1 (Uniform convergence from below).**

$$\forall u:\mathbb{R}\to\mathbb{R},d:\mathbb{N}\to\mathbb{N},
\operatorname{ContinuousOn}\left(u, I\right) \land \operatorname{Tendsto}\left(d, atTop, atTop\right)\implies 
\exists M:\mathbb{N}\to\mathbb{R},
(\forall n\in \mathbb{N},\operatorname{maxError}\left(u, n, M(n)\right)) \land \operatorname{Tendsto}\left(M, atTop, \operatorname{nhds}\left(0\right)\right) \land 
(\forall n\in \mathbb{N},x\in I,B_{n}(u)(x)-M(n)\le u(x) \land \lvert B_{n}(u)(x)-M(n)-u(x)\rvert \le 2M(n)) \land 
\operatorname{TendstoUniformlyOn}\left((k,x)\mapsto B_{d(k)}(u)(x)-M(d(k)), u, atTop, I\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.maximum_corrected_uniform` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

For continuous real u on I = [0,1], compactness supplies the attained absolute error M(n) for every n. The notation maxError records both the bound and its attainment. The polynomial evaluation equals Mathlib's Bernstein approximation on I, so M(n) is the supremum norm of its error and tends to zero. The corrected values are below u, with absolute error at most 2M(n). These bounds give uniform convergence along any degrees d(k) tending to infinity, in particular d(k) = k and d(k) = 2^(k+1).

**Theorem 1.2 (When midpoint correction gives a lower bound).**

$$\forall u:\mathbb{R}\to\mathbb{R},n\in \mathbb{N},\operatorname{ConvexOn}\left(I, u\right) \land 0<n\implies 
((\forall x\in I,B_{n}(u)(x)-\operatorname{midpointError}\left(u, n\right)\le u(x)) \iff \operatorname{maxError}\left(u, n, \operatorname{midpointError}\left(u, n\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.midpoint_below_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

The nonnegative Bernstein weights sum to one and have the evaluation point as the weighted mean of the grid nodes at positive degree. Jensen's inequality therefore makes the raw error nonnegative on I for convex u. The midpoint-corrected polynomial lies below u on all of I exactly when this absolute error attains its maximum at the midpoint.

**Definition 1.3 (The symmetric quartic).**

$$\forall x\in \mathbb{R},q(x)=\frac{1}{2}+(x-\frac{1}{2})^{4}$$

*Formalization.* `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.quartic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

The quartic is centered at the midpoint of the unit interval.

**Theorem 1.4 (Midpoint overshoot and dyadic decrease).**

$$\operatorname{Continuous}\left(q\right) \land \operatorname{admissible}\left(q\right) \land (\forall x\in \mathbb{R},q(1-x)=q(x)) \land 
\operatorname{maxError}\left(q, 2, \frac{9}{256}\right) \land \operatorname{midpointError}\left(q, 2\right)=\frac{1}{32} \land 
B_{2}(q)(\frac{1}{4})-\operatorname{midpointError}\left(q, 2\right)-q(\frac{1}{4})=\frac{1}{256} \land 
(\forall M,N\in \mathbb{R},\operatorname{maxError}\left(q, 2, M\right) \land \operatorname{maxError}\left(q, 4, N\right)\implies B_{4}(q)(\frac{1}{4})-N<B_{2}(q)(\frac{1}{4})-M)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.quartic_obstructions` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peter Occil (2026). *Open Questions on the Bernoulli Factory Problem*. URL: <https://peteroupc.github.io/bernreq.html#Other_Questions>.

*Commentary.*

The quartic is continuous, symmetric, and admissible, meaning convex on I with values in (0,1]. With t = x(1−x), the raw errors at degrees two and four are 3t/8−t² and 17t/64−29t²/32. The degree-two error has maximum 9/256 at x = 1/4 and midpoint value 1/32. Subtracting the midpoint error leaves an excess of 1/256 at x = 1/4. At degree four the error at x = 1/5 is 193/10000, larger than 147/8192 at x = 1/4. Thus the degree-four maximum correction lies strictly below the degree-two correction at x = 1/4, where the degree-two correction equals the quartic.

## References

- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.maximum_corrected_uniform`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.midpoint_below_iff`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.quartic`
- Truth anchor: `D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionConvergence.quartic_obstructions`
- Dependency: [D5/S3/Analytic/SeriesInequalities/OccilBernsteinCorrectionRefutation](OccilBernsteinCorrectionRefutation.md)
